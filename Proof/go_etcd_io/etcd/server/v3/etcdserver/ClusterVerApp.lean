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
    E.RO r ⊢ membership.rcVerApp cl ∗ (membership.rcVerApp cl -∗ E.RO r) := by
  obtain ⟨-, -, -, γB, H, hRO, -, B, al, st, lp, -, -, hH, -⟩ := hE
  rw [hRO]
  subst hH
  iintro H
  iunfold srvRestOwnH at H
  icases H with ⟨Hown, Hobj⟩
  iunfold srvObjsOn at Hobj
  icases Hobj with ⟨Hal, Hau, Hle, Hcl⟩
  iunfold clusterBeOn at Hcl
  icases Hcl with ⟨Hf, Hva⟩
  iframe Hva
  iintro Hva
  iunfold srvRestOwnH
  iframe Hown
  iunfold srvObjsOn
  iframe Hal Hau Hle
  iunfold clusterBeOn
  iframe Hf Hva

/-- `roVerApp` through `srvRestAt`. -/
theorem srvRestAt_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (T : LeaseTable) (r : apply.RestM) :
    srvRestAt E T r ⊢ membership.rcVerApp cl ∗ (membership.rcVerApp cl -∗ srvRestAt E T r) := by
  cases hlg : E.lg
  · simp only [srvRestAt, hlg, Bool.false_eq_true, ↓reduceIte]
    exact roVerApp hE r
  · simp only [srvRestAt, hlg, ↓reduceIte]
    iintro ⟨⟨%f, %Hf, Hro⟩, H2, H3, H4⟩
    ihave ⟨Hva, Hback⟩ := roVerApp hE _ $$ Hro
    iframe Hva
    iintro Hva
    ihave Hro := Hback $$ Hva
    iframe H2 H3 H4
    iexists f
    iframe Hro
    ipureintro; exact Hf

/-- `roVerApp` through `srvRestTB`. -/
theorem srvRestTB_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (γr : ReadNames) (T : LeaseTable) (A : List EntryModel) :
    srvRestTB E γr T A ⊢ membership.rcVerApp cl ∗ (membership.rcVerApp cl -∗ srvRestTB E γr T A) := by
  cases hlg : E.lg
  · simp only [srvRestTB, hlg, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨H, HL⟩
    ihave ⟨Hva, Hback⟩ := roVerApp hE _ $$ H
    iframe Hva
    iintro Hva
    iframe HL
    iapply Hback $$ Hva
  · simp only [srvRestTB, hlg, ↓reduceIte]
    iintro ⟨Hat, Hev⟩
    ihave ⟨Hva, Hback⟩ := srvRestAt_verApp hE _ _ $$ Hat
    iframe Hva
    iintro Hva
    iframe Hev
    iapply Hback $$ Hva

/-- `roVerApp` through `srvRestT` (the claim half kept). -/
theorem srvRestT_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (γr : ReadNames) (T : LeaseTable) (c : w64) (A : List EntryModel) :
    srvRestT E γr T c A ⊢ membership.rcVerApp cl ∗ (membership.rcVerApp cl -∗ srvRestT E γr T c A) := by
  unfold srvRestT
  iintro ⟨H, Hc⟩
  ihave ⟨Hva, Hback⟩ := srvRestTB_verApp hE γr T A $$ H
  iframe Hva
  iintro Hva
  iframe Hc
  iapply Hback $$ Hva

/-- `roVerApp` through `srvRestM`. -/
theorem srvRestM_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (on : Bool) (γr : ReadNames) (A : List EntryModel) :
    srvRestM E γr A ⊢
      membership.rcVerApp cl ∗ (membership.rcVerApp cl -∗ srvRestM E γr A) := by
  cases on
  · exact srvRestT_verApp hE γr _ _ A
  · exact srvRestT_verApp hE γr _ _ A

/-- `roVerApp` through `applyBuiltR`. -/
theorem applyBuiltR_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (C : AuthC) (b : GoInterface) (γr : ReadNames) (ai₀ c₀ : w64)
    (x₀ : apply.ApplyKV) (A₀ : List EntryModel) (ai rt₀ : w64) :
    applyBuiltR C s γ ci b E γr ai₀ c₀ x₀ A₀ ai rt₀ lw ⊢ membership.rcVerApp cl ∗
      (membership.rcVerApp cl -∗ applyBuiltR C s γ ci b E γr ai₀ c₀ x₀ A₀ ai rt₀ lw) := by
  iintro H
  iunfold applyBuiltR at H
  icases H with ⟨%st₀, %a, %t, %f, %g₀, %sa₀, H1, %H2, H3, H4, H5, H6, H7, H8, H9, H10, H11,
    H12, H13, H14, H15, Hrest, H17, H18, H19, #H20⟩
  ihave ⟨Hva, Hback⟩ := srvRestM_verApp hE C.isOn γr A₀ $$ Hrest
  iframe Hva
  iintro Hva
  ihave Hrest := Hback $$ Hva
  iunfold applyBuiltR
  iexists st₀, a, t, f, g₀, sa₀
  iframe H1 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 Hrest H17 H18 H19 H20
  ipureintro; exact H2

/-- **`start` borrows the version share from the built restart form** (`HBr`). -/
theorem srvBuiltRestartR_verApp {s : Loc} {γ : ApplyNames} {ci : Loc} {E : apply.AEnv GF} {cl : Loc}
    (hE : srvEnvOk s γk γ ci E cl γr0 lw) (C : AuthC) (b : GoInterface) (γr : ReadNames) (γn : RNNames GF)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) :
    srvBuiltRestartR C s γ ci b E γr γn ai₀ at₀ c₀ x₀ lw ⊢ membership.rcVerApp cl ∗
      (membership.rcVerApp cl -∗ srvBuiltRestartR C s γ ci b E γr γn ai₀ at₀ c₀ x₀ lw) := by
  iintro H
  iunfold srvBuiltRestartR at H
  icases H with ⟨%P, %HP, Hms, Hloop, Happ, Happly, Hso⟩
  ihave ⟨Hva, Hback⟩ := applyBuiltR_verApp hE C b γr ai₀ c₀ x₀ _ _ _ $$ Happly
  iframe Hva
  iintro Hva
  ihave Happly := Hback $$ Hva
  iunfold srvBuiltRestartR
  iexists P
  iframe Hms Hloop Happ Happly Hso
  ipureintro; exact HP

end lemmas

end EtcdGrove
end Perennial
