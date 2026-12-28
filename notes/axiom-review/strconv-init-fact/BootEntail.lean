module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot

/-! Scratch: what `isPkgInit` in `bootstrapContract`'s precondition does to a statement assuming it. -/
@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- the contract before the change (the pushed head's text), with `X` added to the post -/
def contract0 (pre X : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) : IProp GF :=
  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool),
      ({{ pre ∗ ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        wal.bootRes cfg ∗ srvTermPos γ.cl ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); X ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          bootOk cfg γ id ctxs N dir b (Lk := Lk) (rd := rd) (Ir := Ir)) }}))

instance contract0_pers (pre X : IProp GF) (cfg) (U) (γ) (id) (ctxs) (N) (dir) :
    Persistent (contract0 (GF := GF) pre X cfg U γ id ctxs N dir) := by unfold contract0; infer_instance

abbrev srvInit : IProp GF := isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver

/-- `contract0` at the package's initialization is the new `bootstrapContract`. -/
theorem contract0_new (cfg) (U) (γ) (id) (ctxs) (N) (dir) :
    contract0 (GF := GF) srvInit iprop(emp) cfg U γ id ctxs N dir ⊣⊢ bootstrapContract cfg U γ id ctxs N dir := by
  constructor
  · iintro #H; iunfold contract0 at H; iunfold bootstrapContract; imodintro
    iintro %Lk %Ir %rd %Φ !> Hp HΦ
    iapply H $$ %Lk %Ir %rd Hp; iintro !> %b %err ⟨-, Hq⟩; iapply HΦ $$ Hq
  · iintro #H; iunfold contract0; iunfold bootstrapContract at H; imodintro
    iintro %Lk %Ir %rd %Φ !> Hp HΦ
    iapply H $$ %Lk %Ir %rd Hp; iintro !> %b %err Hq; iapply HΦ; iframe Hq

/-- The contract without the precondition gives the new one. -/
theorem old_new (cfg) (U) (γ) (id) (ctxs) (N) (dir) :
    contract0 (GF := GF) iprop(emp) iprop(emp) cfg U γ id ctxs N dir ⊢ bootstrapContract cfg U γ id ctxs N dir := by
  iintro #H; iunfold contract0 at H; iunfold bootstrapContract; imodintro
  iintro %Lk %Ir %rd %Φ !> ⟨-, Hp⟩ HΦ
  iapply H $$ %Lk %Ir %rd [Hp]
  · iframe Hp
  iintro !> %b %err ⟨-, Hq⟩; iapply HΦ $$ Hq

/-- `internal/strconv`'s three new facts are part of the server's initialization. -/
theorem srvInit_strconv : srvInit (GF := GF) ⊢ internal.strconv.isInit := by
  iintro #H
  ihave #Hs : isPkgInit (PROP := IProp GF) pkg_id.internal.strconv $$ [H]
  · iPkgInit
  iapply internal.strconv.isInit_access $$ Hs

/-- The new contract gives itself with those facts in the post: they add nothing to a statement assuming it. -/
theorem new_strconv (cfg) (U) (γ) (id) (ctxs) (N) (dir) :
    bootstrapContract (GF := GF) cfg U γ id ctxs N dir ⊢
      contract0 srvInit internal.strconv.isInit cfg U γ id ctxs N dir := by
  iintro #H; iunfold contract0; iunfold bootstrapContract at H; imodintro
  iintro %Lk %Ir %rd %Φ !> ⟨#Hi, Hp⟩ HΦ
  ihave #Hs := srvInit_strconv $$ Hi
  iapply H $$ %Lk %Ir %rd [Hp]
  · iframe Hi Hp
  iintro !> %b %err Hq; iapply HΦ; iframe Hs Hq

#print axioms old_new
#print axioms new_strconv
#print axioms contract0_new
end Perennial.EtcdGrove
end
