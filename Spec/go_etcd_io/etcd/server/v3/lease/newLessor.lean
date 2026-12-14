/-
`lease.newLessor(lg, b, cluster, cfg)` (`lessor.go:212-249`): the `*lessor` `NewLessor` wraps in the
`Lessor` interface. Lean-first (no Rocq counterpart); prove-ps2-newlessor5, 2026-11-21: what retires
`NewLessor`'s axiom (`NewLessor.lean` is `newLessor`'s statement at the interface).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Recover
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorSlot
public import Proof.go_etcd_io.etcd.server.v3.lease.NoExpiryCond

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`newLessor(lg, b, cl, cfg)`**: `NewLessor.spec` at the `*lessor` `lp` it returns (`NewLessor`
converts it to the `Lessor` interface, `lessorIface lp`); why each clause is true of the Go code is in
`NewLessor.spec`'s docstring. -/
abbrev lease.newLessor.spec : Prop :=
  ∀ (lg : Loc) (cl : GoInterface) (cfg : go_etcd_io.etcd.server.v3.lease.LessorConfig)
    (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp) (GA : w64 → IProp GF)
    (S : GoString → Prop) (r : GMap GoString backend.BktData) (mono : Bool)
    (recs : List (w64 × w64 × w64)) (reqOf : w64 → w64) (Lr : List w64)
    (Wl : GName → List w64 → Nat → IProp GF) (Wlp : GName → w64 → Nat → IProp GF) (Wlg : GName → w64 → Nat → Rat → IProp GF)
    (Wt : GName → w64 → Int → IProp GF) (Ws : GName → Nat → IProp GF)
    (Ψ : Nat × List w64 → IProp GF) (a0 : Nat) (nx : Bool) (cap : Bool) (N : Prop),
  (∀ (γl : GName) (id : w64) (t : Int), Wt γl id t ⊢ iprop(⌜cap = true → t = 946080000⌝)) →
  (N → lease.noExpiryCondE cap) →
  S go!"lease" → mvcc.leaseParams d.P →
  backend.bktEnts ((r.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc →
  (∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1) → Lr.Perm (recs.map (·.1)) → (∀ x ∈ recs, x.2.2 = W64 0) →
  (∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000) →
  1 ≤ sint.Z cfg.MinLeaseTTL' ∧ sint.Z cfg.MinLeaseTTL' ≤ 946080000 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      (⌜lg = null⌝ ∨ zapLoggerOk lg) ∗
      ⌜sint.Z cfg.leaseRevokeRate' = 0 ∨
        (995 ≤ sint.Z cfg.leaseRevokeRate' ∧ sint.Z cfg.leaseRevokeRate' ≤ 1333333333)⌝ ∗
      lease.clusterOk cl ∗
      backend.isBackend d.γB d.P W Pk d.be ∗ backend.bOpen d.γB qo ∗ ownToks d.γB.wb 2 ∗
      backend.rbPart d.γB S r ∗ □ ([∗list] id ∈ recs.map (·.1), GA id) ∗
      □ (∀ (γl : GName) (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗
        Wt γl id (sint.Z (lease.grantTTL cfg.MinLeaseTTL' tr))) ∗
      □ Ψ (a0, recs.map (·.1)) ∗
      ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.lease.newLessor)) (Val #lg))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
      (Val #cl)) (Val #cfg))
  {{ (lp : Loc), RET #lp; backend.bOpen d.γB qo ∗
      backend.rbOwnIn d.γB S (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) ∗
      ∃ γl : GName, lease.lessorInv lp γl ∗ lease.lessorModeIs γl mono ∗
      lease.lessorCfg lp ∗ lease.lF go!"minLeaseTTL" lp ↦□ cfg.MinLeaseTTL' ∗
      lease.lessorExpiredC lp GA N ∗ lease.lessorGuard γl GA ∗
      ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders - 1) (), lease.lessorRdOf γl) ∗
      lease.lessorPoolAuth γl ∗
      lease.leaseOwn γl Lr ∅ ∗ lease.lessorWinTie γl [] ∗ lease.leaseEver γl (recs.map (·.1)) ∗
      lease.leaseRevokers γl Lr ∗
      lease.rdOwn γl func.nil ∗
      lease.lessorBeOn lp d.be ∗ lessorApplyOk lp ∗
      lease.lessorStopTok lp ∗
      □ ([∗list] x ∈ recs, lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
      (∃ ls : List Loc, ⌜ls.length = recs.length⌝ ∗
        lease.lessorAt γl 0 (lease.recMap (recs.zip ls), ∅, lease.recTTLs cfg.MinLeaseTTL' recs)) ∗
      lease.epochHalf γl 0 ∗ lease.epochEnded γl 0 ∗ lease.lessorTimePins γl Wl Wlp Wlg ∗ lease.lessorTtlPin γl Wt ∗ lease.lessorStartPin γl Ws ∗
      lease.ltOwn γl [(0, a0, recs.map (·.1))] ∗ lease.ltPsiPin γl Ψ ∗ lease.lessorNx γl nx ∗
      lease.lessorCap γl cap }}

/-- **`newLessor(lg, b, cl, cfg)` at the caller's lessor name `γl`** (F2's P-L1, 2026-11-26): `newLessor.spec`
with the lessor's ghost name chosen by the caller (a distributed start, one per member), from half of `γl`'s
ghost map's authority at `∅` and the start's slot `lease.lessorSlot γl` holding the other half; the post at
`γl` (the slot then publishes the lessor's history law, `lease.newLessor_alloc_at`). -/
abbrev lease.newLessor.specAt : Prop :=
  ∀ (lg : Loc) (cl : GoInterface) (cfg : go_etcd_io.etcd.server.v3.lease.LessorConfig)
    (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp) (GA : w64 → IProp GF)
    (S : GoString → Prop) (r : GMap GoString backend.BktData) (mono : Bool)
    (recs : List (w64 × w64 × w64)) (reqOf : w64 → w64) (Lr : List w64) (γl : GName)
    (Wl : GName → List w64 → Nat → IProp GF) (Wlp : GName → w64 → Nat → IProp GF) (Wlg : GName → w64 → Nat → Rat → IProp GF)
    (Wt : GName → w64 → Int → IProp GF) (Ws : GName → Nat → IProp GF)
    (Ψ : Nat × List w64 → IProp GF) (a0 : Nat) (nx : Bool) (cap : Bool) (N : Prop),
  (∀ (γl : GName) (id : w64) (t : Int), Wt γl id t ⊢ iprop(⌜cap = true → t = 946080000⌝)) →
  (N → lease.noExpiryCondE cap) →
  S go!"lease" → mvcc.leaseParams d.P →
  backend.bktEnts ((r.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc →
  (∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1) → Lr.Perm (recs.map (·.1)) → (∀ x ∈ recs, x.2.2 = W64 0) →
  (∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000) →
  1 ≤ sint.Z cfg.MinLeaseTTL' ∧ sint.Z cfg.MinLeaseTTL' ≤ 946080000 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      (⌜lg = null⌝ ∨ zapLoggerOk lg) ∗
      ⌜sint.Z cfg.leaseRevokeRate' = 0 ∨
        (995 ≤ sint.Z cfg.leaseRevokeRate' ∧ sint.Z cfg.leaseRevokeRate' ≤ 1333333333)⌝ ∗
      lease.clusterOk cl ∗
      backend.isBackend d.γB d.P W Pk d.be ∗ backend.bOpen d.γB qo ∗ ownToks d.γB.wb 2 ∗
      backend.rbPart d.γB S r ∗ □ ([∗list] id ∈ recs.map (·.1), GA id) ∗
      □ (∀ (γl : GName) (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗
        Wt γl id (sint.Z (lease.grantTTL cfg.MinLeaseTTL' tr))) ∗
      □ Ψ (a0, recs.map (·.1)) ∗
      ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.lease.newLessor)) (Val #lg))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
      (Val #cl)) (Val #cfg))
  {{ (lp : Loc), RET #lp; backend.bOpen d.γB qo ∗
      backend.rbOwnIn d.γB S (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) ∗
      lease.lessorInv lp γl ∗ lease.lessorModeIs γl mono ∗
      lease.lessorCfg lp ∗ lease.lF go!"minLeaseTTL" lp ↦□ cfg.MinLeaseTTL' ∗
      lease.lessorExpiredC lp GA N ∗ lease.lessorGuard γl GA ∗
      ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders - 1) (), lease.lessorRdOf γl) ∗
      lease.lessorPoolAuth γl ∗
      lease.leaseOwn γl Lr ∅ ∗ lease.lessorWinTie γl [] ∗ lease.leaseEver γl (recs.map (·.1)) ∗
      lease.leaseRevokers γl Lr ∗
      lease.rdOwn γl func.nil ∗
      lease.lessorBeOn lp d.be ∗ lessorApplyOk lp ∗
      lease.lessorStopTok lp ∗
      □ ([∗list] x ∈ recs, lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
      (∃ ls : List Loc, ⌜ls.length = recs.length⌝ ∗
        lease.lessorAt γl 0 (lease.recMap (recs.zip ls), ∅, lease.recTTLs cfg.MinLeaseTTL' recs)) ∗
      lease.epochHalf γl 0 ∗ lease.epochEnded γl 0 ∗ lease.lessorTimePins γl Wl Wlp Wlg ∗ lease.lessorTtlPin γl Wt ∗ lease.lessorStartPin γl Ws ∗
      lease.ltOwn γl [(0, a0, recs.map (·.1))] ∗ lease.ltPsiPin γl Ψ ∗ lease.lessorNx γl nx ∗
      lease.lessorCap γl cap }}

end spec

end EtcdGrove
end Perennial
