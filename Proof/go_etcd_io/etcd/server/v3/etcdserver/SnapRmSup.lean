/- Lean-first (no Rocq counterpart).

**`Release`'s removal facts as a supply consumed after the snapshot's commit** (d4-hSC lentstart, 2026-12-11; ledger
"d4-hSC lentstart: `snapshot`/`snapshotIfNeededAndCompactRaftLog.specBatch` take the removal facts at entry"; E #92
7615873257). `snapshot` commits the KV (`server.go:2144`) before `Release` (`:2165`), so the removal facts below the
applied index `ai` are needed only after the commit. Until then the specs took them at entry, from the server's removal
counter (`srvSnapDir s γm ∗ monoNatLbOwn γm ai`), which a lent start does not have: its removal facts are the data
store's, raised at the durable commit.

* `srvSnapDirR s Rm`: `srvSnapDir`'s rows with the snapshot directory's removal facts `Rm` exposed (no counter);
* `srvKVSyncedAt E ai`: what the snapshot's commit gives: the synced data `D` of the server's current backend `B`
  (`bSynced B.γB D`, `E.BkTie = srvBkTie B`) storing a consistent index `k` at least `ai` (`metaIs D (k, t)`);
* `srvRmSup E ai Rm Rt Own Cb Hn`: the supply, persistent: from the witness, the handed log's positive-WAL witness `Hn`
  (WAL lead 80: what a lent start's floor raise reads; the snapshot has it from its non-empty handed log, `rnWalTokA`'s
  conversion) and the caller's resource `Rt` (given back), the
  local snapshot evidence at `ai` and, once the WAL sync certifies that index, removal facts strictly below it. A plain start's at `Rt := True` from its own counter (`srvSnapDir_sup`); a lent
  start's at its ticket, from the store's floor raise.

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapTake
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The disk snapshot's directory at the removal facts `Rm`** (persistent; see the file header): `srvSnapDir`'s rows
with `Rm` exposed. -/
def srvSnapDirR (γ : SrvRaft) (id : w64) (s : Loc) (Rm : w64 → IProp GF) : IProp GF :=
  iprop(∃ (stp ss : Loc) (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF),
    (∃ h : WalH GF, isWalStorage (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) h ss) ∗
    rnStorageAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.storage.ty) #stp : GoInterface) ∗
    snap.isSnapshotter ss sd ∗ rnSnapInv γ id sd γd img Rm)

instance srvSnapDirR_persistent (γ : SrvRaft) (id : w64) (s : Loc) (Rm : w64 → IProp GF) :
    Persistent (srvSnapDirR (GF := GF) γ id s Rm) := by
  unfold srvSnapDirR; infer_instance

/-- **The snapshot's commit, synced at a consistent index at least `ai`** (persistent; see the file header). -/
def srvKVSyncedAt (E : apply.AEnv GF) (ai : w64) : IProp GF :=
  iprop(∃ (B : mvcc.KBReal) (D : backend.Data) (k t : w64),
    ⌜E.BkTie = srvBkTie B ∧ metaIs D (k, t) ∧ uint.Z ai ≤ uint.Z k⌝ ∗ backend.bSynced B.γB D)

instance srvKVSyncedAt_persistent (E : apply.AEnv GF) (ai : w64) :
    Persistent (srvKVSyncedAt (GF := GF) E ai) := by
  unfold srvKVSyncedAt; infer_instance

/-- **The removal facts' supply** (persistent; see the file header). -/
def srvRmSup (E : apply.AEnv GF) (ai : w64) (Rm : w64 → IProp GF) (Rt : IProp GF)
    (Own : w64 → IProp GF := fun _ => iprop(True))
    (Cb : Nat → IProp GF := fun _ => iprop(True)) (Hn : IProp GF := iprop(True)) : IProp GF :=
  iprop(□ (srvKVSyncedAt E ai -∗ Hn -∗ Rt -∗ |NC={⊤}=> Rt ∗ □ Own ai ∗
    □ (Cb (uint.nat ai) -∗ ∀ j : w64, ⌜uint.Z j < uint.Z ai⌝ -∗ Rm j)))

instance srvRmSup_persistent (E : apply.AEnv GF) (ai : w64) (Rm : w64 → IProp GF) (Rt : IProp GF)
    (Own : w64 → IProp GF) (Cb : Nat → IProp GF) (Hn : IProp GF) :
    Persistent (srvRmSup (GF := GF) E ai Rm Rt Own Cb Hn) := by
  unfold srvRmSup; infer_instance

/-- **A plain start's supply**: the server's removal counter past `ai` gives the facts below `ai` at once (`Rt :=
True`, the witness unused). -/
theorem srvSnapDir_sup (γ : SrvRaft) (id : w64) (s : Loc) (γm : GName) (E : apply.AEnv GF) (ai : w64) :
    srvSnapDir (GF := GF) γ id s γm ∗ monoNatLbOwn γm (uint.nat ai) ⊢
      ∃ Rm : w64 → IProp GF, srvSnapDirR γ id s Rm ∗ srvRmSup E ai Rm iprop(True) := by
  iintro ⟨#Hsd, #Hlb⟩
  iunfold srvSnapDir at Hsd
  icases Hsd with ⟨%stp, %ss, %sd, %γd, %img, %Rm, #Hws, #Hstf, #Hss, #Hinv, #Hrm⟩
  iexists Rm
  isplitr
  · iunfold srvSnapDirR
    iexists stp, ss, sd, γd, img
    iframe Hws Hstf Hss Hinv
  iunfold srvRmSup
  iintro !> - - - Hnc !>
  iframe Hnc
  isplitr; · itrivial
  isplitr; · imodintro; itrivial
  iintro !> - %j %hj
  iapply Hrm
  iapply monoNatLbOwn_le (uint.nat j + 1) (by
    have := uint_nat_eq j
    have := uint_nat_eq ai
    omega) $$ Hlb

end defs

end EtcdGrove
end Perennial
