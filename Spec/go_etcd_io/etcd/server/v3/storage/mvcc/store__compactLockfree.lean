/-
`store.compactLockfree` (`kvstore.go`) (2026-10-13, unit 5a).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LockArm
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CmpRecs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Check the records with the resources still held by restore. Only after
the read returns may the caller put the flag in the writer invariant. -/
def mvcc.resumeEntry (s : Loc) (W : IProp GF) : IProp GF :=
  iprop(∃ (b : GoInterface) (db : DFrac) (r : mvcc.CmpRecs) (R : IProp GF),
    ⌜r.resumes = true⌝ ∗ mvcc.resumeRead b R r ∗ s.[store, go!"b"] ↦{db} b ∗ R ∗
    ((s.[store, go!"b"] ↦{db} b : IProp GF) -∗ R -∗ |={⊤}=> W))

/-- `compactLockfree` resumes a job interrupted by a crash. Its first check
returns false. The handoff then provides the same lagging state and queue
as for the ordinary update and captures any remaining resources in the
continuation to the caller's result `F`. The timer may hold a share of
the writer token, so we accept the caller's actual fraction `q`. -/
abbrev mvcc.store.compactLockfree.atShare (s : Loc) (γ : mvcc.StoreNames)
    (rev : w64) (cp : Int) (P : IProp GF) (hk : Option val)
    (Pre Q Post : IProp GF) (dq : DFrac) (X Y : IProp GF) (q : Qp) : Prop :=
  ∀ F : IProp GF, mvcc.storeCmp γ → cp < sint.Z rev → 1 ≤ sint.Z rev →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.resumeEntry s iprop(
        (mvcc.isStore s γ ∗ mvcc.muInvLag s γ (sint.Z rev) cp ∗ mvcc.compactRightR s γ (sint.Z rev) ∗
          mvcc.crevPermAt γ (sint.Z rev) ∗ mvcc.lockCtxM γ P hk Pre Q Post dq ∗ mvcc.storeRT γ ∗
          mvcc.kbWTSupplyM γ.kb ∗ ghostVar γ.wr 1 () ∗ mvcc.api.shareTok γ.api q ∗ X ∗
          mvcc.storeReq γ X (fun _ => Y)) ∗
        (∀ ch : GoChan, (mvcc.storeRT γ ∗ mvcc.lockBackM γ P hk dq ∗ ghostVar γ.wr 1 () ∗
          mvcc.api.shareTok γ.api q ∗ mvcc.muInvAt s γ 1 (sint.Z rev) ∗
          mvcc.compactRightR s γ (sint.Z rev) ∗ mvcc.crevLb γ.idx (sint.Z rev) ∗ Post ∗
          mvcc.compactChan ch (mvcc.compactDone s γ (sint.Z rev)) ∗ mvcc.lagTok γ (sint.Z rev) cp ∗ Y) -∗ F)) }}
    (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"compactLockfree")) (Val #rev))
  {{ (ch : GoChan) (err : GoInterface), RET (PairV #ch #err); ⌜err = GoInterface.nil⌝ ∗ F }}

abbrev mvcc.store.compactLockfree.specAt (q : Qp) : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (rev : w64) (cp : Int) (P : IProp GF) (hk : Option val)
    (Pre Q Post : IProp GF) (dq : DFrac) (X Y : IProp GF),
    mvcc.store.compactLockfree.atShare s γ rev cp P hk Pre Q Post dq X Y q

abbrev mvcc.store.compactLockfree.spec : Prop :=
  mvcc.store.compactLockfree.specAt (GF := GF) (hG := hG) 1

end spec

end EtcdGrove
end Perennial
