/-
**The apply thread's share of the cluster's version slot, borrowed from its built resources** (AR-8,
2026-12-02, `notes/axiom-review/recover-translated.md`): the share (`membership.rcVerApp`) is in the
cluster's part of the server's objects (`clusterBeOn`, in `srvObjsOn`), which the rest resource
`E.RO` holds at every value (`srvEnvOk`); `start` borrows it from the apply thread's built resources
(`srvBuiltRestartR`, the apply loop not started yet) for its three `ClusterVersion()` calls and gives
it back. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft} {γk : KVNames}

/-- **The rest resource lends the version share**: of the server's `E.RO` (`srvEnvOk`), at any value. -/
theorem roVerApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (r : apply.RestM) :
    E.RO r ⊢ ∃ γcv bv, membership.rcVerAppAt cl γcv bv ∗ (∀ b', membership.rcVerAppAt cl γcv b' -∗ E.RO r) := by
  obtain ⟨-, -, -, γB, H, hRO, -, B, al, st, lp, -, -, hH, -⟩ := hE
  obtain ⟨secured, hRO, -⟩ := hRO
  rw [hRO]
  subst hH
  iintro H
  iunfold srvRestOwnAtH at H
  icases H with ⟨Hown, Hobj⟩
  iunfold srvObjsOn at Hobj
  icases Hobj with ⟨Hal, Hau, Hle, Hcl⟩
  iunfold clusterBeOnU at Hcl
  icases Hcl with ⟨Hf, %γcv, %b, #Hc, Hg⟩
  iexists γcv, b
  isplitl [Hg]
  · iunfold membership.rcVerAppAt; iframe Hg; iexists _; iexact Hc
  iintro %b' Hva
  iunfold membership.rcVerAppAt at Hva
  icases Hva with ⟨-, Hg⟩
  iunfold srvRestOwnAtH
  iframe Hown
  iunfold srvObjsOn
  iframe Hal Hau Hle
  iunfold clusterBeOnU
  iframe Hf
  iexists γcv, b'
  iframe Hc Hg

/-- `roVerApp` through `srvRestAt`. -/
theorem srvRestAt_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (T : LeaseTable) (r : apply.RestM) :
    srvRestAt E T r ⊢ ∃ γcv bv, membership.rcVerAppAt cl γcv bv ∗ (∀ b', membership.rcVerAppAt cl γcv b' -∗ srvRestAt E T r) := by
  cases hlg : E.lg
  · simp only [srvRestAt, hlg, Bool.false_eq_true, ↓reduceIte]
    exact roVerApp hE r
  · simp only [srvRestAt, hlg, ↓reduceIte]
    iintro ⟨⟨%f, %Hf, Hro⟩, H2, H3, H4⟩
    ihave ⟨%γcv, %bv, Hva, Hback⟩ := roVerApp hE _ $$ Hro
    iexists γcv, bv
    iframe Hva
    iintro %b' Hva
    ihave Hro := Hback $$ %b' Hva
    iframe H2 H3 H4
    iexists f
    iframe Hro
    ipureintro; exact Hf

/-- `roVerApp` through `srvRestTB`. -/
theorem srvRestTB_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (γr : ReadNames) {k0 : Nat} (T : LeaseTable) (A : List EntryModel) :
    srvRestTB E γr k0 T A ⊢ ∃ γcv bv, membership.rcVerAppAt cl γcv bv ∗ (∀ b', membership.rcVerAppAt cl γcv b' -∗ srvRestTB E γr k0 T A) := by
  cases hlg : E.lg
  · simp only [srvRestTB, hlg, Bool.false_eq_true, ↓reduceIte]
    exact roVerApp hE _
  · simp only [srvRestTB, hlg, ↓reduceIte]
    iintro ⟨Hat, Hev⟩
    ihave ⟨%γcv, %bv, Hva, Hback⟩ := srvRestAt_verApp hE _ _ $$ Hat
    iexists γcv, bv
    iframe Hva
    iintro %b' Hva
    iframe Hev
    iapply Hback $$ %b' Hva

/-- `roVerApp` through `srvRestT` (the claim half kept). -/
theorem srvRestT_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (γr : ReadNames) {k0 : Nat} (T : LeaseTable) (c : w64) (A : List EntryModel) :
    srvRestT E γr k0 T c A ⊢ ∃ γcv bv, membership.rcVerAppAt cl γcv bv ∗ (∀ b', membership.rcVerAppAt cl γcv b' -∗ srvRestT E γr k0 T c A) := by
  unfold srvRestT
  iintro ⟨H, Hc⟩
  ihave ⟨%γcv, %bv, Hva, Hback⟩ := srvRestTB_verApp hE γr T A $$ H
  iexists γcv, bv
  iframe Hva
  iintro %b' Hva
  iframe Hc
  iapply Hback $$ %b' Hva

/-- `roVerApp` through `srvRestM`. -/
theorem srvRestM_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (on : Bool) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    srvRestM E γr k0 A ⊢ ∃ γcv bv, membership.rcVerAppAt cl γcv bv ∗ (∀ b', membership.rcVerAppAt cl γcv b' -∗ srvRestM E γr k0 A) := by
  cases on
  · exact srvRestT_verApp hE γr _ _ A
  · exact srvRestT_verApp hE γr _ _ A

/-- `roVerApp` through `applyBuiltR`. -/
theorem applyBuiltR_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (C : AuthC) (b : GoInterface) (γr : ReadNames) {k0 : Nat} (ai₀ c₀ : w64)
    (x₀ : apply.ApplyKV) (A₀ : List EntryModel) (ai rt₀ : w64) (qo : Option Qp := none)
    -- (ledger "Amendment D1 start at the families") the applier's channel and backend row
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn) :
    applyBuiltR C s γ ci b E γr k0 ai₀ c₀ x₀ A₀ ai rt₀ lw qo Chan be ⊢ ∃ γcv bv, membership.rcVerAppAt cl γcv bv ∗
      (∀ b', membership.rcVerAppAt cl γcv b' -∗ applyBuiltR C s γ ci b E γr k0 ai₀ c₀ x₀ A₀ ai rt₀ lw qo Chan be) := by
  iintro H
  iunfold applyBuiltR at H
  icases H with ⟨%st₀, %a, %t, %f, %g₀, %sa₀, H1, %H2, H3, %Hbt, H4, H5, H6, H7, H8, H9, H10, H11,
    H12, H13, H14, H15, Hrest, H17, H18, H19, #H20⟩
  ihave ⟨%γcv, %bv, Hva, Hback⟩ := srvRestM_verApp hE C.isOn γr A₀ $$ Hrest
  iexists γcv, bv
  iframe Hva
  iintro %b' Hva
  ihave Hrest := Hback $$ %b' Hva
  iunfold applyBuiltR
  iexists st₀, a, t, f, g₀, sa₀
  iframe H1 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hrest H17 H18 H19 H20
  ipureintro; exact ⟨H2, Hbt⟩

/-- **`start` borrows the version share from the built restart form** (`HBr`). -/
theorem srvBuiltRestartR_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (C : AuthC) (b : GoInterface) (γr : ReadNames) {k0 : Nat} (γn : RNNames GF)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) :
    srvBuiltRestartR C s γ ci b E γr k0 γn ai₀ at₀ c₀ x₀ lw ⊢ ∃ γcv bv, membership.rcVerAppAt cl γcv bv ∗
      (∀ b', membership.rcVerAppAt cl γcv b' -∗ srvBuiltRestartR C s γ ci b E γr k0 γn ai₀ at₀ c₀ x₀ lw) := by
  iintro H
  iunfold srvBuiltRestartR at H
  icases H with ⟨%P, %HP, Hms, Hloop, Happ, Happly, Hso⟩
  ihave ⟨%γcv, %bv, Hva, Hback⟩ := applyBuiltR_verApp hE C b γr ai₀ c₀ x₀ _ _ _ $$ Happly
  iexists γcv, bv
  iframe Hva
  iintro %b' Hva
  ihave Happly := Hback $$ %b' Hva
  iunfold srvBuiltRestartR
  iexists P
  iframe Hms Hloop Happ Happly Hso
  ipureintro; exact HP

end lemmas

end EtcdGrove
end Perennial
