/- Lean-first (no Rocq counterpart).

**The cross-generation record's definitions** (I-W; moved out of `real/WalPreRec.lean` by WAL lead 39, 2026-12-13, an
import-order fix): `walDangQF`, `walHistCertsKQ`, `walPreCertsAt`, `walPreCertsR`, `walPreRecR`, `walDangR`, `storeRecR`
and their instances, below `real/WalKeepROps.lean`, so that the code's side of the closed store (`walCodeRC`) carries
the store's record `storeRecR` at its own area (WAL lead 29, #92 7677436910). Their lemmas stay in `WalPreRec.lean`.
Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walNz walWrites walNz_prefix WalAbs walAbsOfHist walAbsOfHist_cons walReadsOf walHistH_crashK
  walKeep_crashK raftProtoX_of_crashW SDK walLentAt)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-W; WAL lead 16, B') **The suffix's snapshot records are above the commit `c`**: with `c` a history's last commit
and its commits monotone, no read of the history finds them valid. -/
def walSnapsAbove (B : WalHist) (c : w64) : Prop :=
  ∀ m al, WalOpG.snap m al ∈ B → uint.nat c < uint.nat m.Index'

/-- (I-W; WAL lead 18, the coordinator's ruling after #92 7675654883) **The carry of a history's dangling snapshot
records**: every live snapshot record above the history's last commit is valid, and its index is in the member's
cross-generation form `QF γf` (what a torn `Save` that revives it needs: codex-1, #92 7675407387). -/
def walDangQF (cl : Cluster) (QF : GName → w64 → IProp GF) (Hs : WalHist) : IProp GF :=
  iprop(□ ∀ (m : SnapshotMetadataM) (al : Bool),
    ⌜WalOpG.snap m al ∈ walLive Hs ∧ uint.nat (walLastHS Hs).Commit' < uint.nat m.Index'⌝ -∗
      snapshotValid cl (SnapshotM.mk [] m) ∗ ∃ γf : GName, □ QF γf m.Index')

instance walDangQF_persistent (cl : Cluster) (QF : GName → w64 → IProp GF) (Hs : WalHist) :
    Persistent (walDangQF cl QF Hs) := by unfold walDangQF; infer_instance

/-- (I-W) **The scan projection at one base.** A read at the saved commit suffices for
the newest valid pair. The carry covers dangling records revived by a later save.
Only the owner needs the stronger all-commits read in `CertBaseK`. -/
def walHistCertsKQ (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (QF : GName → w64 → IProp GF)
    (Hs : WalHist) (n : Nat) : IProp GF :=
  iprop(∃ (σ0 : StorContents) (k : Nat), ⌜k ≤ n ∧ k ≤ Hs.length ∧ walRead (Hs.take k) = some σ0 ∧
    (∀ j, k ≤ j → j ≤ Hs.length →
      uint.nat (walLastHS (Hs.take k)).Commit' ≤ uint.nat (walLastHS (Hs.take j)).Commit')⌝ ∗
    walSnapDur sd σ0 ∗ walHistCerts cl sd (Hs.drop k) ∗ walDanglingValid cl sl (Hs.take k) ∗
    walRecvSaved sl Hs k ∗ walDangQF cl QF (Hs.take k))

instance walHistCertsKQ_persistent (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF)
    (QF : GName → w64 → IProp GF) (Hs : WalHist) (n : Nat) :
    Persistent (walHistCertsKQ cl sl sd QF Hs n) := by unfold walHistCertsKQ; infer_instance

/-- (I-W) **A pre-crash history's certificates, across generations**: what raft's owner held of the history `H0` at the
crash of the generation that wrote it (scan certificates through a mark `n`, at that generation's hook `sd` and snapshot
location `sl`, of a prefix `take t` of it; its saved commits monotone; (WAL lead 18) with the carry `walDangQF` at its
base: `walHistCertsKQ`), with that generation's certificates converted to
the member's cross-generation form `QF γf`. (WAL lead 16, B': ruling "A + B" of #92 7675313864) The suffix past `t`
holds no snapshot record a read of `H0` can find valid (`walSnapsAbove` the last commit): a drop record written before
its sync, or catch-up's snapshot record synced before its `Save`, needs no certificate. Generation-free (no `WalGS`), so a
later crash re-carries it unchanged. -/
def walPreCertsAt (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) (H0 : List (WalOpG WalEnt)) :
    IProp GF :=
  iprop(∃ (γf : GName) (sl : Option GName) (sd : w64 → IProp GF) (n t : Nat),
    walHistCertsKQ cl sl sd QF ((walSrvHist H0).take t) n ∗
    ⌜walCommitMono (walSrvHist H0) ∧ n ≤ t ∧ t ≤ (walSrvHist H0).length ∧ (walSrvHist H0).take n <+: Hc ∧
      walSnapsAbove ((walSrvHist H0).drop t) (walLastHS (walSrvHist H0)).Commit'⌝ ∗
    □ (∀ j, sd j -∗ QF γf j) ∗ □ (∀ γd j, ⌜sl = some γd⌝ -∗ snapSaved γd j -∗ QF γf j))

instance walPreCertsAt_persistent (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist)
    (H0 : List (WalOpG WalEnt)) : Persistent (walPreCertsAt cl QF Hc H0) := by
  unfold walPreCertsAt; infer_instance

/-- (I-W) The same, at the generation that wrote `H0` (its local ghost state, existential: the record is
generation-free; (WAL lead 25) the global part is the ambient one, which every generation shares). -/
def walPreCertsR (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) (H0 : List (WalOpG WalEnt)) :
    IProp GF :=
  iprop(∃ L0 : GooseLocalGS GF, □ walPreCertsAt (hG := ⟨hG.goose_globalGS, L0⟩) cl QF Hc H0)

instance walPreCertsR_persistent (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist)
    (H0 : List (WalOpG WalEnt)) : Persistent (walPreCertsR cl QF Hc H0) := by
  unfold walPreCertsR; infer_instance

/-- (I-W) **The cross-generation record of a WAL area** (ruling 2 of #92 7673056834): every pre-crash history the
area's generation names for its directory (`walPreH`) is certified (`walPreCertsR`). -/
def walPreRecR (a : WalA GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(□ ∀ H0, WalFs.walPreH a.dir H0 -∗ walPreCertsR cl QF Hc H0)

instance walPreRecR_persistent (a : WalA GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    Persistent (walPreRecR a cl QF Hc) := by
  unfold walPreRecR; infer_instance

/-- (I-W; WAL lead 16, ruling A of #92 7675313864, at no snapshot location; WAL lead 18, as a carry) **The dangling
snapshot records of the history `Hc` are valid, their indices in the member's form** (`walDangQF`), at the generation
that knew it (existential, as `walPreCertsR`: generation-free). What the pre-handoff crash's certificates of `Hc` need at
a base at its end (`walHistCertsKQ_atEnd`, at no location: catch-up's snapshot record has no saved file, its index is the
backend's, `srvSnapSd`'s floor arm). -/
def walDangR (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) : IProp GF :=
  iprop(∃ L0 : GooseLocalGS GF, □ walDangQF (hG := ⟨hG.goose_globalGS, L0⟩) cl QF Hc)

/-- (I-W; WAL lead 25) `walDangQF` reads only the global ghost state: it moves between local parts. -/
instance walDangR_persistent (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    Persistent (walDangR (GF := GF) cl QF Hc) := by
  unfold walDangR; infer_instance

/-- (I-W) **The restart store's cross-generation record** (ruling 3 of #92 7673712634; WAL lead 10): the record of the
store's area `a` at the store's history at rest (`histAtR γw Hs0`, `histRecR`'s), fixed at the store's allocation
(`storeR_allocW33R`). A persistent conjunct beside `storeInvR`: it records no state that changes. (WAL lead 16, ruling A
of #92 7675313864) And the history at rest's dangling snapshot records valid (`walDangR`, carried from the crash that left
the WAL at rest: `walRestWR`), for the pre-handoff crash's certificates of `Hs0`. -/
def storeRecR (a : WalA GF) (γw : GName) (cl : Cluster) (QF : GName → w64 → IProp GF) : IProp GF :=
  iprop(∃ Hs0 : WalHist, histAtR γw Hs0 ∗ walPreRecR a cl QF Hs0 ∗ walDangR cl QF Hs0)

instance storeRecR_persistent (a : WalA GF) (γw : GName) (cl : Cluster) (QF : GName → w64 → IProp GF) :
    Persistent (storeRecR a γw cl QF) := by
  unfold storeRecR; infer_instance

end defs

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
