# Findings on the design doc

Source: [Valkey Durability: Synchronous Replication Architecture](https://docs.google.com/document/d/15-VWM9KR2dfG4Y05RVF3tOnaVoYgKhmiFQ8jJZtxirg/edit?tab=t.0#heading=h.2sacx7to1xu)
(local copy: `design-doc.txt`). F1-F12 were reviewed by a three-model panel
(gpt-5.6-terra, kimi-k3, grok-4.7).

The findings come from bounded model checking. Each TLC result is a named
configuration in `spec/`; `spec/expected.tsv` records its expected outcome and
`spec/regress.sh` re-checks it. The TLC output files are not kept in the
repository, so rerun a configuration to see its trace. F3 and F4 are
observations from writing the model and have no counterexample.

Where a fix is also proven in Lean without bounds, the entry names the theorem:
F1, F2, F5, the incarnation check, and the lease timing (F11, F12). For F1, F2,
F5, the incarnation check and the survival condition there is also a Lean
counterexample: a run of the model with that item removed, every step checked
by Lean. Bounds are stated with each result.

## F1. Promotion after takeover can lose an acknowledged write

**Status:** confirmed by TLC. 2 of 3 reviewers call it a doc gap. The third
calls it an ambiguity, because the PacificA sentence in section 2 can be read
as covering it.

**Doc text involved**
- Section 4, promotion step 1: the primary waits until the replica's acked
  offset is "at or past the primary's committed offset".
- Section 2: after promotion, a new primary's local view "can be behind
  writes the old primary had already acknowledged". The new primary "treats
  every write in its log as committed once it has reconciled with the
  remaining sync replicas, and only then serves clients."
- Section 5, "Committing the new primary's tail": the tail "commits the
  normal way: once every replica in the new sync replica set has
  acknowledged it".
- Section 2, commit rule: the committed offset advances only while the sync
  set has at least min-sync-replicas members.

**Counterexample** (`Shard_m_docAsWrittenLossFenced`, 25 states, no crash, lease fence on so the deposed primary cannot contribute):
1. n1 is the primary and n2 is a sync replica. A write commits and the
   client gets OK.
2. n2 takes over. Its committed offset is still 0 (it never received
   REPLCONF COMMIT for the write), even though its log holds the write.
3. n2 promotes empty replica n3. The catch-up check passes because ack 0 is at
   or past committed 0. n3 is committed as eligible.
4. n3 takes over with an empty log. The acknowledged write is gone.

**Why the section 2 sentence does not close it:** "only then serves
clients" does not cover promotion or full resync. Also, when no sync replica
remains, the section 5 rule freezes the committed offset, so
"reconciliation" either never completes or does nothing.

**Proposed doc change:** after a takeover, promotion catch-up (step 1)
and full resync are measured against the log the new primary inherited,
not against its own committed offset. Following PacificA, that log holds
every committed write. ~~The new primary accepts client writes only once it
has committed that log.~~ (Not needed for safety: the Lean proofs hold
without it, and `SyncReplication.committed_inherited_first` shows a new
primary still commits every inherited offset before any later one. Limits:
the lemma is about offsets, not about which offsets the early writes take,
and it does not cover a deposed node whose log a Resync truncated below its
inherited end.) The commit itself still follows the normal rule
(it needs min-sync-replicas acks). It must not bypass that rule, as
reviewers pointed out in step 3. Otherwise a new primary left with no
eligible replica could never reach the minimum again.

**Model:** `CatchUpPoint` / switch `ReconcileFirst` in `spec/Shard.tla`.
The trace needs 6 configuration changes: the loss becomes client-visible
only once the empty new primary commits and acknowledges a conflicting
write. Safe runs (iteration 2, merged model): `Shard_m_safe` 24.2M distinct
states, `Shard_m_safeMin0` 46.1M (3 nodes, 2 writes, 5 config changes,
1 crash, no restarts); `Shard_f_safe` 1.04M (1 write, with restarts). The
counts are as reported at the time; reproduce them with `spec/regress.sh`
(the first two take several hours each).

**Proof status (CoreRecon):** the fix as proposed, with promotion catch-up
and full resync measured against the inherited log while unreconciled, is
proven safe in Lean for every min-sync value (`SyncReplication.safety`,
`ackSafety`, `ackedHeld`; `spec/CoreRecon.tla`). Core's stricter rule (no
promotion or resync until reconciled) is safe but deadlocks at min-sync ≥ 1
after a takeover that leaves no sync replica: `CoreRecon_strictReachLoneReconMin1`
explores the full state space without ever reconciling such a primary,
while `CoreRecon_ReachLoneReconMin1` (the fix) reconciles it in 12 states.
Lean counterexample without the fix: `SyncReplication.noReconcile_unsafe`
(16 steps). AddToSyncSet's catch-up guard cannot simply be dropped either:
`SyncReplication.noCatchUp_unsafe` deletes it and, after a write commits on n0
and n1, has n0 count and promote n2, which has acknowledged nothing (13 steps).
That AddToSyncSet is one the doc's own step 1 already forbids; F1 is about the case
the doc's guard lets through.
Full resync of an eligible replica is excluded by the model, as the doc says
(eligible replicas ahead of the new primary are demoted first):
`SyncReplication.resyncEligible_unsafe` (12 steps) resyncs one from a primary
that restarted from a stale file. Requiring instead that the resync source
thinks it is primary also works (a scratch Lean build, not in the
repository), but the proof then
needs one more invariant conjunct; the model keeps the doc's rule.

## F2. Held replies must be fenced by primaryship, not only by offset

**Status:** confirmed by TLC, and all 3 reviewers agree.

**Proof status:** with the F1 and F2 fixes, no acknowledged write is lost,
for any number of nodes and any log length. `SyncReplication.ackSafety` and
`ackedHeld` prove it for every min-sync value, with restarts with and without
data, given the F5 fix and the survival condition (see below). Neither covers
forced failover. Writes are identified by offset and the primaryship's
replication ID, and the
fence uses the node's local, possibly stale view of its primaryship. Without
the reply fence, `CoreAck_noReplyFence` (TLC) and `SyncReplication.noReplyFence_unsafe`
(Lean, 16 steps) acknowledge a write that is not in the history. Reviewed in
round 4: sound within that scope.

Section 1 releases a held reply when the committed offset passes a bare
offset boundary in the output buffer. Offsets are reused after a full
resync.

**Counterexample** (`Shard_m_noStepDown`, min-sync = 0, 18 states): n1
holds the reply for write 2 at offset 1. n3 takes over, and n1 is resynced
to an empty log. n1 is later re-elected and puts a different write at
offset 1, which then commits. The old reply for write 2 is released as OK.
The client is told a write succeeded that is not in the history.

Section 5 says a primary that steps down "returns UNCOMMITTED" for held
replies. It does not say this must happen before any other primary action.
It also does not say the boundary carries the primaryship.

**Proposed doc change:** every reply boundary carries the replication ID
of the primaryship that set it. A reply is released as OK only while that
node is still primary with the same replication ID. The ID needs no
ordering, only freshness: the takeover gives the new primary a fresh
replication ID, and any other change of a primary's ID also picks a fresh
one. The Lean proof uses only that each such ID was never used before. Once
the node stops being primary, or its ID changes, the reply is UNCOMMITTED.

## F3. The doc's reason for "no split brain" is wrong; the conclusion holds

Section 5: "A deposed primary can't commit, because ... it can no longer
collect acknowledgements from its whole sync replica set." In the model, a
deposed primary that has not yet learned the new configuration *does* advance
its committed offset, using acks from replicas that also have not learned it.
Safety still holds because of the two ordering rules in section 4: a replica
counts toward commits before it becomes eligible, and becomes ineligible
before anything commits without it. The doc should give the ordering rules as
the reason.

## F4 (minor). Gaps the model had to fill in

- **Expiry below min-sync-replicas.** "New writes are rejected" applies to
  client writes. Expiry and eviction deletes keep piling up uncommitted.
- **Held replica reads below min-sync-replicas.** A replica can't tell the
  primary is below the minimum, so the UNCOMMITTED release in the fault table
  only applies on the primary.
- **UNCOMMITTED then commit.** A write answered UNCOMMITTED may still commit
  later, which takes effect after its response. That is not linearizable for
  that write. The doc means this ("treat it like a timeout"), but it should
  say so.

## F5. A restarted primary must rebuild its sync set from the config

**Status:** confirmed: without the fix a committed write can be lost. The
reviewers split 2/3 on calling it a doc gap when only the invariant was known
to break (see "History" below); the loss found since settles it.

The sync set the primary counts acks from lives in memory, while the doc
records eligibility in Cluster V2. Section 5, "Restarts", says only that
lease state is in memory. A primary that restarts with its data comes back
with an empty sync set and can commit without an eligible replica.

**Counterexample** (Lean `SyncReplication.noRebuild_unsafe`, 14 steps,
min-sync = 1; TLC `CoreRestart_noRebuildMin1`, 10 states, breaks the same
invariant):
1. n0 is primary. It counts n1, makes it eligible, and writes.
2. n0 restarts with its data. Its sync set is empty.
3. n2 replicates and acknowledges the write; n0 counts n2 and makes it
   eligible.
4. n0 commits with n2's ack only. n1 is eligible and authoritative but does
   not have the committed write.

**Loss** (`CoreRestart_noRebuildMin1Loss`, 22 states, nodes n1-n3): after the
restart n1 commits with only n3's ack; n2, still eligible and without the
write, takes over, resyncs n1 and commits a different write at offset 1. The
lost write was committed but not acknowledged (its held reply was dropped at
the restart). `CoreRestart_noRebuildMin1Ack` shows an acknowledged write
missing from an authoritative node.

**Proposed doc change:** a primary that restarts with its data rebuilds its
sync set from the eligible replicas in the current configuration (whose
incarnations match), discards cached acks, and commits nothing until fresh
acks arrive.

**Proof status:** with the fix, `SyncReplication.safety`, `ackSafety` and
`ackedHeld` (Lean, every min-sync, any number of nodes, unbounded restarts)
prove that every authoritative node holds the committed history and no
acknowledged write is lost, given the survival condition at every restart
without data. `commit_two_copies` shows min-sync >= 1 puts each committed
write on two authoritative nodes.

**History:** the first counterexample (`Shard_f_noRestoreMin1`, 12 states)
broke only the invariant. Within Shard's bounds (one client write) no loss was
found: `Shard_f_noRestoreMin1Loss` is clean at 5 and 6 configuration changes
(4.04M distinct states). One reviewer traced an earlier version of that
counterexample to a flaw in my model (reconciliation bypassed
min-sync-replicas); that flaw was fixed and the invariant still broke.
CoreRestart (commit 370ca9d) then found the loss above.

## F13. A restart from a stale persistence file must not keep the incarnation

**Status:** found from a CodeRabbit comment on [valkey#5286](https://github.com/valkey-io/valkey/pull/5286)
(thread on line 335, "Restarted nodes rejoin as ineligible"). Confirmed by TLC
and Lean: with the doc as written, a committed and acknowledged write can be
lost. Not yet reviewed by the panel.

A replica acknowledges a write once it has applied it in memory. Without
`appendfsync always` it can crash and restart from an RDB or AOF that predates
writes it already acknowledged. Section 6 changes the incarnation only on a
restart *without* data, so this node keeps its incarnation and its eligibility,
the takeover check lets it through, and the primary still counts the stale
acknowledgement.

**Counterexample** (Lean `SyncReplication.staleRestoreKeepsInc_unsafe`, 12 steps,
min-sync = 1, every other fix on; TLC `CoreRestart_staleKeepMin1`, 9 states):
1. n0 is primary. It counts n1 and makes it eligible.
2. n0 writes; n1 replicates and acknowledges; n0 commits (the write is
   committed on n0 and n1).
3. n1 learns the latest configuration, then restarts from a file holding none
   of its log (`k = 0`). It keeps its incarnation.
4. n1 is eligible and authoritative without the committed write.

**Loss** (`CoreRestart_staleKeepMin1Loss`, 11 states, two restarts): after step
2 n0 releases the reply (the client has OK), n1 restarts as above, then n0
restarts empty. The survival guard holds, because n1 is still authoritative, but
n1 does not hold the write: no authoritative node does, and `AckedDurable` is
violated. `CoreRestart_staleKeepMin1Ack` shows the acknowledged write missing
from an authoritative node one step earlier.

**The smallest trace** (`CoreRestart_staleKeepMin0`, 5 states, min-sync = 0) is
the primary itself: n0 writes twice, commits one, restarts from a file holding
nothing, and is still primary without the committed write.

**Proposed doc change (proven safe):** a node keeps its incarnation across a
restart only if the data it restores covers every offset it has acknowledged,
as a replica to its primary or as a primary to its clients (its commit point);
otherwise it takes a new incarnation and rejoins as after a restart without
data. The implementation must therefore persist the highest acknowledged offset
together with the data it covers, or acknowledge only after fsync.

**Weaker rules checked and rejected by TLC** (`StaleRestore` constant in
`spec/CoreRestart.tla`):

| Rule | What it bounds | Result |
|---|---|---|
| `keepInc` (the doc) | nothing | `staleKeepMin0`, `Min1`, `Min1Ack`, `Min1Loss` violated |
| `commit` | the committed offset the node knows | `staleCommitMin1` violated: a replica's own commit point is 0 |
| `ackOnly` | acknowledgements sent as a replica | `staleAckOnlyMin0`, `Min1` violated: a primary's commits are not acknowledgements it sent, so the initial primary may restore anything |
| `ackHigh` | acknowledgements sent as a replica and commits made as a primary | `safeMin0`, `safeMin1`, `twoCopiesMin1` pass |

So `k >= ackHigh[n]` is not stronger than needed in either direction TLC can
see: dropping the commit side loses the primary case, and the committed offset
alone says nothing for replicas.

**Proof status:** `SyncReplication.safety`, `ackSafety`, `ackedHeld` and
`commit_two_copies` now include the action (`InstantStep.restartPartialKeep` under the
rule, `InstantStep.restartPartialFresh` otherwise). The invariant gained a per-node
high-water mark `ackHigh` with three facts: a primary's record of a replica's
acknowledgement is within the replica's mark (`ackedHigh`), every authoritative
node's mark covers the committed history (`histAck`), and every deposed
primary's fence is within the mark of the current primary and of every
authoritative replica (`DeposedFenced.primAck`, `DeposedFenced.eligHolds`). With those, a
node that keeps a prefix covering its mark still holds everything the proof
needs it to hold.

**Model note:** the kept prefix after a new incarnation is a starting point for
resync; the proof never used that a restarted-empty node's log is empty, so the
two cases share their proofs. The acknowledgement layer now routes every restart
through its own actions, which drop the node's held replies, as `held' =
DropHeld(n)` does in the TLA+; before, it also allowed a restart that kept them.

## Incarnation check on primaryship

**Status:** found while modelling restarts (CoreRestart). Not yet reviewed by
the panel as a separate finding; it is in the Lean write-up, which was
reviewed adversarially.

Section 6 says the takeover compare-and-set checks the incarnation, so a node
that came back empty cannot be promoted. That is not enough: the node may
already be the primary.

**Counterexample** (Lean `SyncReplication.noIncCheck_unsafe`, 13 steps,
min-sync = 1, every other fix on):
1. A write commits on n0 (primary) and n1 (eligible).
2. n0 restarts empty, with a new incarnation. n1 keeps the write.
3. n0 keeps acting as primary on its stale configuration. It counts n2, whose
   log is empty, and makes it eligible.
4. n2 is authoritative without the committed write.

TLC `CoreRestart_noIncMin1` finds the same violation with all three
incarnation checks below removed at once.

**Proposed doc change:** a node acts as primary (counts replicas, changes
eligibility, commits, releases replies) only while its own configuration
records its current incarnation.

**Scope:** the model also checked incarnations in two other places, and
each has now been settled on its own. Counting a replica into the sync set
(`AddToSyncSet` in Lean, `Count` in the TLA+ spec) needs no incarnation check: the proofs never used it, and the guard
has been removed from the Lean model. Counting toward min-sync-replicas
(`Writable`) does need it, for the two-copies property rather than for safety:
`SyncReplication.noIncWritable_oneCopy` (23 steps, min-sync = 1) has a replica
restart empty, stay listed as eligible, catch up and be counted again; the
primary then commits with it as its only sync member, and after the commit
the primary is the only authoritative node. The data is on the replica, but
the replica cannot take over. **Proposed doc change:** a sync replica counts
toward min-sync-replicas only while it is eligible with the incarnation the
configuration records for it.

## Early removal of a counted replica (a qualifier, not a defect)

Section 4: "If the replica falls behind or fails before step 4, the primary
simply removes it from the commit calculation." The Lean model has this as
`RemoveFromSyncSet`. "Before step 4" is
load-bearing: dropping a replica that is already eligible lets the primary
commit without it (`SyncReplication.removeFromSyncSetElig_unsafe`, 14 steps, min-sync = 1;
TLC `Core_earlyDrop`, `CoreRecon_earlyDropMin1`, `CoreRestart_earlyDropMin1`).
"Not yet eligible" is read in the primary's own configuration, and that is
enough: the proofs hold with no requirement that the primary knows the latest
configuration, so a deposed primary may drop such a replica too. (An earlier
version of the model required it; the proof no longer does.) The primary's own
configuration lags the latest one while its step-4 compare-and-set is in flight; the
next entry is the rule that covers that window.
**Proposed doc change:** keep "before step 4" as written: early removal
applies before the primary proposes the step-4 compare-and-set, or after it
learns the compare-and-set failed. Knowing the latest shard configuration is
not needed in addition.

## Write-ahead replicas: proved with truncation; four rules shown needed, three not needed in the model

The Lean model now has write-ahead replicas beside write-behind ones (design §2): a node
chooses its mode while it holds nothing; a write-ahead replica logs on arrival, applies
only up to its committed view, and its reads return what it has applied. Truncation
(§5, "Truncating a write-ahead replica's log") is part of the proven step relation, under
this rule: **only a node that acts as primary and has confirmed through the cluster bus
that it is still primary answers with a truncation offset** (in the model: it thinks it
is primary and knows the latest configuration). Every theorem covers it: `safety`,
`ackSafety`, `lease_safety`, `noStaleRead`, `heldRead_committed` and `linearizable`. A
new theorem, `SyncReplication.appliedCommitted`, shows that what a write-ahead replica
has applied is always committed. The design's current rule lets any node that thinks it
is primary answer; the proof does not cover that rule. Counterexamples
(`Counterexamples/WriteAhead.lean`):
- **Truncate where the secondary ID ended, not at the new primary's log end**
  (`SyncReplication.truncAtEnd_unsafe`, 24 steps, min-sync = 1): an eligible replica
  truncated at the new primary's log end keeps an old entry, acknowledges the new
  primary's next one, and the commit leaves it without the committed history.
- **Only a node acting as primary answers with a truncation offset**
  (`SyncReplication.truncNotPrimary_unsafe`, 12 steps, min-sync = 1): a primary that
  restarted from an empty file with a new incarnation, still named primary, truncates an
  eligible replica below a committed write. This is review finding 19, now checked.
- **A restart applies only up to the applied offset**
  (`SyncReplication.restartApplies_unsafe`, 6 steps): a restart that applies the whole
  restored log puts an uncommitted write in the keyspace.
- **A full sync does not count as applied** (`SyncReplication.resyncSnapshotApplied_unsafe`,
  16 steps): a write-ahead replica fully resynced during the new primary's reconciliation
  gets the uncommitted inherited log; counting the snapshot's offset as committed and
  applied puts it in the keyspace. The design's earlier wording ("resets to the snapshot's
  offset") allowed this; the fix in progress (reset to the committed offset the primary
  sends, or 0, and serve nothing until the committed offset passes the snapshot's offset)
  matches the model, which resets both to 0.

Not needed in the model: **resetting the committed offset on a truncation, or on a full
resync**. The model's committed view never passes the committed history, and committed
offsets are never reused across replication histories: a truncation answered by a node
acting as primary keeps every committed entry, so an old committed view still covers only
committed entries. In Valkey the committed offset a replica holds is a number in the
sender's offset space, and offsets are reused after a full resync, so the reset is still
the safe rule to state; the model cannot tell the two apart.

Not needed in the model: **"never truncate below the applied offset"**. It is implied by
the answering rule: with the guard removed the whole proof builds, and
`truncate_applied_le` shows the applied offset is at most the truncation offset (what a
replica has applied is committed, and the answering node, being the cluster's primary,
holds the committed history, which no truncation offset cuts into). The real code may
keep it as a defensive check.

Unproven: **whether the answering node must have confirmed it is still primary**. The
proof uses that half of the rule; a short search found no counterexample with a deposed
primary, still thinking it is primary, answering, and none was built.

**Proposed doc changes**, beyond the full-sync fix already in progress:
- Say what the acknowledged offset drops to on a truncation: to the truncation offset.
- Say that only a node that acts as primary and has confirmed through the cluster bus
  that it is still primary answers with a truncation offset; a chained replica (one
  serving PSYNC to its own replicas) never does.
- A write-ahead new primary that accepts writes before reconciling must first apply its
  inherited log; say that it applies the inherited log before accepting writes, or tracks
  those keys as dirty.
- A write-ahead replica restarted from a file older than its log should apply up to the
  smaller of its recorded applied offset and its restored log.
- Say when the mode may change: the model allows it only on a node that holds nothing.
- Open Question 6 has a coarse answer the model uses: a write-ahead replica serves a lease
  read only once its committed offset and its applied offset both reach the end of its
  log. `linearizable` and `noStaleRead` cover it, truncation included.

## Two-step promotion: keep counting the candidate until the outcome is known

Design §4, promotion step 4: the primary proposes the cluster-bus compare-and-set that
makes the candidate eligible, and learns later whether it committed. The Lean model
now has this: MakeEligible is a proposal (`proposeEligible`) that commits at once in
the latest configuration, and the primary's own configuration catches up only when it
learns the outcome (Learn); until then it records the candidate (`proposing`). Proposal
followed at once by the primary's Learn is the old atomic MakeEligible
(`SyncReplication.learn_proposeEligible`). Two limits: a compare-and-set that fails is
not modelled separately, and the proposal commits in the step that proposes it.

While the compare-and-set is in flight the primary's own configuration still lists the
candidate as not eligible, and two rules are needed:
- **Do not drop the candidate.** Without the guard on RemoveFromSyncSet, n0 drops the
  candidate n1 whose promotion has committed and commits with n2's acknowledgement
  only; the eligible n1 lacks the write (`SyncReplication.proposeEligible_unsafe`,
  `Counterexamples/TwoStepPromotion.lean`, 13 steps, min-sync = 1).
- **Require a primary lease from the candidate before serving primary reads.** If the
  read rule checks the lease only over the replicas the primary lists as eligible, n1
  learns its promotion, waits out its takeover wait, takes over and commits a write,
  and n0 still passes the read rule with a log that misses it
  (`SyncReplication.proposeEligible_stale`, 11 steps, min-sync = 0, margin = 2 × drift,
  in the model itself).

With both rules all the theorems hold (safety, ackSafety, noStaleRead, lease_safety,
linearizable, heldRead_committed), by a simulation of the model with atomic promotion.
One behaviour has no atomic counterpart and is safe: a candidate that restarts with a
new incarnation while its promotion is in flight leaves the sync replica set, and its
primary, which does not yet list it as eligible, may resync it in full; the candidate is
then not authoritative.
**Proposed doc change:** step 4 should say that once the primary has proposed the
compare-and-set it keeps counting the candidate, for commits and for its primary
lease, until it learns the outcome; if the compare-and-set committed, the candidate
leaves only through demotion; if it failed because the primary lost primaryship, the
primary steps down.

## Survival condition (an assumption, not a defect)

The design accepts that committed writes are lost if every member of the sync
replica set loses its data at once (section 6, "Correlated data loss is
detected"). The proofs therefore assume that at every restart without data,
some other authoritative node keeps its data. This entry records that the
guarantee depends on it.

**Counterexample** (Lean `SyncReplication.noSurvivor_loses`, 13 steps; TLC
`CoreRestart_noSurvivorMin0`, `CoreRestart_noSurvivorMin1`): a write commits
on n0 and n1, n1 restarts empty, then n0 restarts empty. No node holds the
write, and no node is authoritative. Because no node is authoritative,
"every authoritative node holds the committed history" holds only vacuously,
so the Lean theorem states the loss directly.

**Proposed doc change:** state the durability guarantee with this condition.
The design's detection of the case (no eligible replica with a matching
incarnation, so the shard stays unavailable) is not proven.

## F6. Re-promotion after a restart: not a doc gap if demotion is atomic

**Status:** withdrawn as a doc gap. The panel split 2/3 the other way. The
counterexample needed the demotion CAS and "stop counting" to be two
separate steps, so that a replica could be made eligible again in between.
Section 4 demotion step 3 says the primary removes the replica "once the
change commits". With that modelled as one step, `Shard_f_noCatchUp` and
`Shard_f_noCatchUpLoss` are clean (2.09M states).
I kept a catch-up re-check at step 4 as defence in depth. Worth one line in
the doc: a replica that reconnects with a new incarnation starts again at
promotion step 1.

## F7. Forced failover to an ineligible node does not fence the old primary

**Status:** confirmed. All 3 reviewers agree, and one rated it critical.
After the review I strengthened the check: the model's committed history
only grows when an authoritative node holds the write. Now the
acknowledged-write check fails directly on a run with no lossy action
(`Shard_f_force`, 13 states, `lossy = FALSE`):
1. n1 is primary and n2 is eligible. n1 executes a write and n2 receives it.
2. The operator forces n3 (ineligible, empty) to primary.
3. n2 has not learned the change and acks n1.
4. n1 commits and replies OK.

The write is in no authoritative copy, and the loss is not operator-visible.
The doc says only that the old primary "may serve stale reads", and that
committed writes the target lacks are lost.

**Proposed doc change (revised, round 5 review):** replica fencing alone
can't stop the old primary, which already holds the ack it needs, and a
fixed lease wait isn't enough because replicas that haven't learned of the
change keep renewing its lease. Both are needed: a lease gate on commits
and replies, and a two-step forced failover (first remove the old
primaryship so replicas stop acking, then install the target once the old
primary confirms or every former sync replica has learned step one and a
lease plus margin has passed). Otherwise, state that acknowledgements issued
until the old primary learns of the change may also be lost. Not
model-checked.

## F8. Leases must also stop the old primary from acknowledging writes

**Status:** 2 of 3 step 4 reviewers call it a doc gap. All agree the doc
does not imply the fix.

The lease rules in section 5 stop **reads** when a primary's lease expires.
Nothing stops the primary from advancing its committed offset or releasing
write replies. In `Leases_docAckF8two` (real timing, 2 nodes), n1 commits
after its lease expired and releases OK after n2's takeover. One reviewer
points out that this particular write is still held by n2, so nothing is
lost in that trace. The data-loss case is the step 3 trace
`Shard_f_noFence`, where a deposed primary releases OK for a write no
authoritative node holds. That trace uses the lease abstraction, not real
timing. Given the Core and CoreRestart results below, real lease timing
alone can't produce the loss without forced failover.

**Proposed doc change:** a valid primary lease is required to advance the
committed offset and to release held write replies, not only to serve
reads.

**Core result:** in Core's model (no restarts, no data loss, no forced
failover), the fix is not needed for no-loss. CoreRestart extends this to
restarts with and without data, given the F5 fix. This does not show the
fence is unneeded in the full protocol: with forced failover it matters
(F7).
In `spec/CoreAck.tla` there is no lease and no "currently primary" guard. A
deposed primary can still commit and release OK
(`CoreAck_ReachDeposedCommit`, `CoreAck_ReachDeposedAck`), yet
`SyncReplication.ackSafety` proves that no acknowledged write is lost. The F8 loss
depends on forced failover (`Shard_f_noFence`). Without forced failover,
the fix still matters for stale reads and for clients being told OK by a
node that is no longer primary.

## F9 (minor). Forced failover can bring lost writes back

`Shard_f_forceResurrect`: after a forced failover drops a committed write,
a second forced failover back to the old primary commits that write again.
The abstract contract says lost writes never reappear. The doc should say
which of these it intends. Both are operator actions.

## F10. REPLCONF COMMIT must renew the read lease only of sync replicas

**Status:** all 3 step 4 reviewers agree it is a doc gap.

Section 5 renews a replica's read lease when the primary's REPLCONF COMMIT
echoes the replica's ack. It never says the echo stops when the replica is
demoted. Counterexample `Leases_noEchoSync` (PrimDur=5, ReadDur=2,
Margin=2, Drift=1): the primary demotes n2 after waiting out its read lease,
as the doc requires (state 3). n2, still connected, sends a new ACK
(states 5-6); the primary's next COMMIT echoes it (state 7); the primary
commits a write n2 lacks (state 9); the COMMIT arrives and renews n2's read
lease (state 10).
(Earlier text said the COMMIT was already in flight; the trace shows it is
sent after the demotion.) The primary commits a write n2 lacks, and n2 serves a linearizable
read of the old value.

**Proposed doc change:** REPLCONF COMMIT renews a read lease only for
replicas in the sync set when it is sent. A COMMIT in flight after the
demotion is harmless, because the lease runs from the echoed ACK's send
time, which the demotion wait covers. (Round 4 review: the earlier text
"clear the lease in the same step" can't be done remotely and isn't
needed.)

**Not modelled (round 4):** Leases.tla makes the read-lease wait and the
demotion CAS one step. In the design the CAS takes time, the replica stays
in the sync set until it commits, and a slow but live replica's acks keep
renewing its lease. Proposed: stop echoing a replica's acks when its
demotion starts, keep counting them, and wait out the lease from the last
echoed ack before proposing the CAS. Not yet model-checked.

## Leases: the read guarantee holds, and each lease rule is needed

**Status:** proven in Lean (`SyncReplication.noStaleRead`, on the Lean branch): with
the two leases of section 5 in the model in real time, and the clock-drift margin
at least twice the drift bound, whenever a node may serve a linearizable read its
log is exactly the committed history. For every min-sync value, any number of
nodes, with restarts. This is the first evidence that the lease rules are
sufficient: the TLC safe runs of `Leases.tla` never finished.

Five runs show the rules are needed (`SyncReplication.noWaitPrim_stale`,
`noWaitRead_stale`, `grantAny_stale`, `grantSync_stale`, `smallMargin_stale`; the
first three and the last match TLC's `Leases_noWaitPrim`, `_noWaitRead`,
`_noEchoSync`, `_smallMargin`): the takeover wait, the demotion wait, granting
read leases only to sync members (F10) and only to eligible ones (a counted,
not-yet-eligible member can be dropped by early removal without a wait), and
the margin bound. The proof also requires a matching incarnation; that part is
shown needed by a sixth run, `grantNoIncRestart_stale` (below).

Further runs settle lease rules the proof uses. A restart must clear the
restarted node's read lease, which is how the model reads "Lease state is kept
in memory" (section 5): a replica that restarts empty and keeps its lease
serves a read of an empty log (`restartKeepsReadLease_stale`). The demotion
wait after a restart is needed: a primary restarts while a replica holds a
read lease from it, demotes the replica at once and commits alone, and the
replica serves a stale read (`restartNoDemotionWait_stale`, with the restart
taking no time). So is the doc's
wait after a takeover before demoting a replica of the old configuration: the
old primary grants a read lease at the last moment it may, the new primary
takes over one tick later, demotes that replica at once and commits alone
(`takeoverNoDemotionWait_stale`, within the "Lease durations" rule at primary
lease 6, read lease 3, drift 1, margin 2; with read lease 2 the lease has
expired by the earliest takeover). And a deposed primary must stop granting
("Leases across a failover"): if `PrimLeaseValid` is dropped from the grant
rule, a deposed primary that has not learned of the takeover echoes an
acknowledgement to a replica still following it, after the new primary has
committed without that replica (`grantWithoutPrimaryLease_stale`).

The takeover half of the doc's restart rule ("A node that restarts waits one
full lease duration before it attempts a takeover") is needed: a restarted
node that skips the wait, treating its primary as long silent, takes over at
once while the old primary still holds its lease from it, and the old primary
serves a stale read (`restartForgetsTimer_stale`, 15 steps). The model
implements the wait by restarting the takeover timer at the restart.
Persisting the timer across the restart also kept every theorem in a scratch
build (not in the repository), but the model has one clock that keeps running
across a restart; a real node can rely on a persisted timer only with a clock
comparable across the restart within the drift bound. No doc change: the
rule as written is what the proof needs.

Rules the model adds to or narrows from the doc, all used by the proof: a
restarted primary waits one read lease plus the margin before demoting anyone
(the doc's restart rule covers takeover and reads, not demotion; a restarted
primary has forgotten when it last heard from each replica, and which
configuration it took over from, so the wait covers every replica, where after
a takeover it covers only replicas of the replaced configuration as the doc
says); and read leases go only to eligible sync members with a matching
incarnation. The incarnation part is shown needed within the "Lease durations"
rule (`grantNoIncRestart_stale`, primary lease 6, read lease 3, drift 1, margin
2): a replica restarted with a new incarnation (from a file missing a write it
acknowledged), still listed eligible, is granted a read lease; the
primary then restarts with its data, rebuilds its sync replica set without it
(stale recorded incarnation), and commits with n2 only. A new primary, by contrast, may
count every eligible replica: leaving out stale-incarnation ones at takeover is
an availability choice, not needed for safety. Planned
demotion (the replica drops its lease on request) is modelled with delayed lease
messages, and the doc's one-line description needs three rules it does not state:
the request closes the connection, a later acknowledgement cancels a confirmed
drop, and a confirmation counts only if no acknowledgement arrived since the
request (Lean `noCloseOnRequest_stale`, `noResetOnAck_stale`,
`noConfirmGuard_stale`; with them `noStaleRead` holds). One observation: the model does not delay
reads after a restart, only clears the restarted node's leases, and the proof
still goes through, so the read half of the doc's restart rule is not needed
for safety. **Proposed doc change:** state the demotion wait after restart (shown needed
above) and the eligible-only grant.

## F11. The doc's drift-margin wording is unsafe if read literally

**Status:** raised independently by all 3 step 4 reviewers.

Section 5, "Timing", says both sides "use monotonic clocks and subtract a
clock-drift margin". If the holder and the grantor subtract the same
margin, the margins cancel. With opposite clock errors, the holder can still
believe its lease is valid after the grantor considers its promise over: an
overlap of up to 2 × drift. The model uses the safe reading: the holder
expires at `Dur - Margin`, the grantor waits the full `Dur`, and
`Margin >= 2 * Drift`.

**Proposed doc change:** state this asymmetry explicitly.

**Proven in Lean** ([`lean/Lease/`](https://github.com/jjuleslasarte/valkey/tree/507173edd28fb5cb290d25e38132be976250d6bb/design-docs/sync-replication-spec/lean/Lease) on `sync-repl-lean`, for every duration, drift and message
delay, in both the additive and the rate-bounded clock model):
- `asym_safe`: with the asymmetric rule, `Margin >= 2 * Drift` rules out
  any overlap.
- `asym_tight`: below that bound an overlap exists.
- `asym_safe_iff`: the two together: safe exactly when `Margin >= 2 * Drift`,
  apart from the degenerate case where the margin is the whole lease.
- `literal_unsafe`: the literal reading (both sides subtract the margin) is
  unsafe for every margin shorter than the lease once drift is positive.

## F12. The "Lease durations" rule leaves out the round trip and needs 2 × drift

**Status:** proven in Lean ([`lean/Lease/Durations.lean`](https://github.com/jjuleslasarte/valkey/blob/507173edd28fb5cb290d25e38132be976250d6bb/design-docs/sync-replication-spec/lean/Lease/Durations.lean) on `sync-repl-lean`). Reviewed with the
Lean write-up, which corrected an earlier claim: `demotion_in_time` gives a
sufficient condition, not an exact one.

Section 5, "Lease durations", says: read lease + time to commit a demotion
to the cluster bus + drift margin < primary lease. The aim is that a failed
sync replica is demoted before the primary's own lease from that replica
expires, so the primary keeps serving reads. Two terms are missing:
- the round trip between the last acknowledgement and the primary's view of
  it;
- a second drift term. Round 4 review corrected the explanation: the
  primary times two intervals on its own clock (the demotion wait from the
  ACK's arrival, and its lease from the data's send), and in the additive
  model each can be off by the drift. The margin already covers the
  cross-node difference.

`doc_condition_insufficient_rtt` and `doc_condition_insufficient_drift`
give counterexamples. With bus delay ≤ B and round trip ≤ Δ,
`demotion_in_time` proves that
ReadDur + B + Δ + Margin + 2·Drift < PrimDur is enough, with Δ the time
from sending data to receiving its ACK and B everything from the end of the
wait to the demotion committing (timers, scheduling, Raft). This is the
additive clock model only; a rate-bounded version is not derived. A
condition with one drift term also fails, so both are needed (witness from
round 5 review: D=2, M=4, ReadDur=2, B=1, Δ=0, PrimDur=10; not yet a Lean
example).

This is an availability issue, not a safety one: if the condition fails,
the primary stops serving reads until the demotion commits, as the doc
already describes.



## Step 4: which lease rules are shown to be needed (corrected)

My first report said removing any of six lease rules gives a stale read.
The review showed that is only half supported:
- **Shown:** takeover waits for the primary lease (`noWaitPrim`). Demotion
  waits for the read lease (`noWaitRead`). The drift margin covers both
  clocks (`smallMargin`); this is a condition of the clock model, see F11.
- **Not shown by TLC:** `noWaitOld`, `noStopGrant` and `noReset`. Lean now
  shows the first two needed: `takeoverNoDemotionWait_stale` (`WaitOldLeases`)
  and `grantWithoutPrimaryLease_stale` (`StopGrant`). `noReset`
  (`ResetOnLearn`, the takeover timer restart on Learn) has no Lean run; the
  restart demotion wait (`restartNoDemotionWait_stale`) has no TLC switch. Their first
  traces never took the disabled action (they were the F10 echo bug). Rerun
  with F10 fixed: no stale read found in one hour for `noWaitOld` and
  `noStopGrant`, and in 10 minutes for `noReset` (its one-hour run was
  interrupted). Either these rules
  are redundant given the others, or the bounds are too small to need them.
- **Config error:** I later shrank the safe configs to PrimDur=4, ReadDur=1.
  With Margin=2 and Drift=1, a read lease is then never valid, so those runs
  could not see a stale replica read. The generator is back at PrimDur=5,
  ReadDur=2.
- Capping timestamp ages in the model (`VIEW`) is sound (2 reviewers
  checked it).

## Held replica reads need the replication-ID check

The design holds a read of a dirty key on a sync replica until the replica's committed
offset passes the write (section 2, "Write path"). Released on the offset alone, such a
read can return a write that was lost: Lean `heldReadNoFence_unsafe` and
`heldReadNoFence_returnsLost` (`Counterexamples/HeldReplicaRead.lean`, two nodes,
`min-sync-replicas = 0`, 31 steps). A read is held on n1 with an uncommitted write; the
primary restarts from a file without it, writes at the same offset and commits; n1 is
fully resynced and learns the offset is committed, and the held read is released with
the lost write. The client history is not linearizable. The same happens at
`min-sync-replicas = 1` (`heldReadNoFence_unsafe_minSync1`, 40 steps): n1 is resynced to
the primary's empty log and counted again before the second write, which then commits
with n1's acknowledgement.

The rule: a replica releases a held read only while it still has the replication ID it
had when the read ran, and answers `UNCOMMITTED` otherwise. This changes the wording of
the doc's section 1, which releases a reply as OK "only while the node is still primary
with that same replication ID". Read literally, that never releases a replica's held
read; for a replica the rule keeps the same-ID condition and drops "still primary".

The rule is enough in the model: with held replica reads in the client layer, released
under the ID check, a released read returns a prefix of the committed history
(`heldRead_committed`) and every client history is still linearizable (`linearizable`),
with `margin ≥ 2 · drift`. The model uses the whole-keyspace form of dirty key tracking:
it holds every read on a replica that has uncommitted entries, until the committed offset
reaches the replica's log end when the read ran, which is the design's rule for
keyspace-wide reads (section 1). The rule costs availability: a replica that reconnects
to a new primary with PSYNC after a failover keeps its data but takes the new ID with
the next streamed entry, so a held read not released by then is answered `UNCOMMITTED`.

## Reads after a full sync or a restart

A full sync from a primary that is still reconciling carries the whole log the primary
inherited, past its committed offset (section 5, "Reconciliation"). A file restored after
a restart can hold writes that never committed too: an AOF holds every write the node
applied. The design tracks dirty keys in memory and marks a key when a write modifies it
(section 1, "Uncommitted key tracking"). Loading a snapshot or a file modifies no key,
and a restart loses the marks, so without a rule the loaded keys count as clean and
reads of them are served at once. At bdc9684 the doc has the rule only for write-ahead
replicas (section 2, "Reads after a full sync"; section 5, "Restarts").

The rule: after a full sync, or a restart with its data, a node holds every read until
its committed offset, learned in its current replication history, passes the offset it
loaded: the snapshot's offset, or the offset its restored data covers. This applies to
write-ahead replicas, write-behind replicas and a restarted primary. Writes the node
applies after that offset are tracked per key as usual.

Without the rule, in the model: its dirty key tracking is whole-keyspace, so every entry
past a node's committed view is dirty, and "the loaded keys count as clean" is a node that
counts what it loaded as committed. Three Lean runs, each in the lease layer with one
action weakened, at `min-sync-replicas = 0`, end in a linearizable read of a write that
has not committed, against property 6 (`NoStaleRead`):
- After a full sync (`resyncCountsSnapshot_stale`, `Counterexamples/ResyncCountsSnapshot.lean`,
  27 steps): n1 takes over with an inherited write that has not committed; n2 full-syncs
  from n1 while n1 is reconciling, counts the snapshot as committed, is counted and made
  eligible, gets a read lease and serves the write. The run's replicas are write-behind; with
  a write-ahead replica the same gap is `resyncSnapshotApplied_unsafe` ("Write-ahead replicas").
- After a replica's restart (`restartCountsLoaded_stale`, `Counterexamples/RestartCountsLoaded.lean`,
  15 steps): n1 acknowledges a write n0 has not committed, restarts with its data, counts
  it as committed, gets a read lease again and serves the write.
- After a primary's restart (`restartCountsLoaded_primaryStale`, 12 steps): n0 restarts
  with a write that has not committed, counts it as committed, regains its primary lease
  from n1 and serves the write.

What enforces the rule in the model is the read rule, not the model's resets of the
committed view and offset at a full sync and a restart. A replica serves a linearizable
read only when its committed view covers its whole log, and the view rises only to its
primary's committed offset, so it never covers an entry that has not committed. A restart
that keeps the committed view satisfies property 6 (`noStaleRead_restartKeepsView`,
`RestartCommittedView.lean`). A full sync that keeps it is argued safe, not proven: the
source holds the committed history up to the replica's view, or has restarted and sends
nothing. A restarted primary that keeps its committed offset is not shown unsafe either;
a scratch build without the reset fails only in the bookkeeping of acknowledgements,
which the restart resets.

**Proposed doc change:** replace the write-ahead paragraph "Reads after a full sync"
(section 2) with the rule above for every node, and refer to it from section 1
("Uncommitted key tracking"), the restart rule in section 5 and the replica rows of
"Consistency and Durability Properties".

**Async replicas (not modelled).** The doc says async replicas receive the stream only
up to the committed offset, so they never hold uncommitted writes ("Architecture
Overview", sections 2 and 4, "Consistency and Durability Properties"). A full sync from a reconciling primary sends
the whole inherited log, and the doc names no replica type there (section 5,
"Reconciliation"). An async replica that full-syncs in that window serves uncommitted
writes to ordinary reads and passes them to its own replicas. A replica that doesn't send
`REPLCONF CAPA SYNC`, including one running an older Valkey version, is treated as async
and can't follow a replica-side rule, so the rule belongs on the primary: a primary that
is still reconciling sends a snapshot past its committed offset only to replicas that
sent `REPLCONF CAPA SYNC`, and starts the snapshot for any other replica once its
committed offset reaches the offset the snapshot covers. The cost is that such a replica
waits until the inherited log commits; no commit waits for it. The Lean model has no
async replica: any follower may hold uncommitted entries, and only linearizable reads
are modelled. Modelling it is tracked in
[valkey-io/valkey#5586](https://github.com/valkey-io/valkey/issues/5586).

## The acknowledgement record is per connection (a rule the doc should state)

Commit and AddToSyncSet read the primary's record of each replica's acknowledgement.
In Valkey that record is `repl_ack_off`, which lives in the replica client and so
starts at 0 on every new connection (`replication.c:1719`) and is raised with the
larger offset (`:1897`). The Lean model now resets it when the primary accepts a
replica's PSYNC. All six properties and linearizability still hold. The invariant states
its acknowledgement facts over a ghost record (`ackedMax`), the highest acknowledgement
since the last restart, takeover or resync, which the per-connection record never
exceeds. So a sync replica that reconnects still holds the committed prefix, and the
primary cannot commit past what the replica acknowledges on its new connection: commits
wait until it acknowledges again. That is an availability cost, not a safety one. Keeping
the record across a reconnect, as the earlier model did, is not shown unsafe.

## Model limits so far

- Step 4: no safe lease run has finished, and the ones offered as evidence
  used configs where replica read leases were never valid (see above).
  They show nothing about replica reads. Not modelled: Cluster V2 commit
  delay during demotion (the doc's "read lease + bus commit + drift <
  primary lease"), restarts waiting one lease, and epoch/incarnation on
  lease traffic. The safe runs `Leases_safe`, `Leases_safe2` and
  `Leases_safe2T7` (PrimDur=5, ReadDur=2) were stopped unfinished on
  4 November when the host disk filled (`Leases_safe2` at 185M distinct
  states) and have not been rerun.
- Step 3: MaxOps = 1 (complete). The MaxOps = 2 run never ran (its config
  was deleted when the configs were regenerated). Config
  learning after a restart is instant, and ACKs carry no epoch or
  incarnation.
- No REPLCONF COMMIT in step 2. Replica committed views are always 0, which is
  what produces F1.
- Bounds are small: 1 key, 2 writes, 3 nodes. Step 2 with 7 config changes
  is clean (251.9M distinct states).
