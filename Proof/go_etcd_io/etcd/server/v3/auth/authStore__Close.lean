/-
Proof of the spec of the same name (R2b-3c part 2, 2026-11-04). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Close

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

theorem auth.authStore.Close.wp_proof : auth.authStore.Close.spec (GF := GF) (hG := hG) := by
  intro st R M γc
  wp_start as ⟨#Hinv, Htpa, Hin⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold authInv at Hinv'
  icases Hinv' with ⟨%Hst, -, -, #HbeG, -, #Hguard, -⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- (#102 item 6) under `beMu`'s write lock, the store closed for good
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$HbeG] as ⟨Hlk, HP⟩
  iunfold beP at HP
  icases HP with ⟨%be, %c, Hbe, Hcl, HP⟩
  wp_auto
  imod (beP_close R M γc be c) $$ Hin HP with ⟨#Hsh, #Hsci, Hout⟩
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hbe Hcl]
  · inext; iunfold beP; iexists be, true; simp only [↓reduceIte]; iframe Hbe Hcl Hsh Hsci
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hguard] as ⟨Hlk, HP⟩
  iunfold enabledP at HP
  icases HP with ⟨%en', Hen', #Hev', Hg⟩
  (try wp_auto)
  cases en'
  · -- disabled: nothing
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hen' Hg]
    · inext; iunfold enabledP; iexists false; iframe Hen' Hg; iexact Hev'
    (try wp_auto)
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iframe Htpa Hsh Hout
  -- enabled: the provider's `disable()` (not an off mode: the provider's contract, #89 1d.2)
  ihave %HMon := enabledVerdict_true_isOn M $$ Hev'
  ihave Htpa := tpAdmin_F _ _ HMon $$ Htpa
  icases Htpa with ⟨%tp, %Atp, #Htp, #HtpokA, HA⟩
  ihave #Htpok := HtpokA
  iunfold tokenProviderOkA at Htpok
  icases Htpok with ⟨%tpi, %Htpi, -, -, #HDisable, -, -, -⟩
  subst Htpi
  (try wp_auto)
  wp_bind (App (Val #(methods tpi.ty go!"disable" tpi.v)) (Val #()))
  iapply HDisable $$ [HA] [-]
  · iexact HA
  inext
  iintro HA
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hen' Hg]
  · inext; iunfold enabledP; iexists true; iframe Hen' Hg; iexact Hev'
  (try wp_auto)
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iframe Hsh Hout
  rw [tpAdmin_ne_off _ _ HMon]; iexists (GoInterface.ok tpi), Atp; iframe HA; iframe #

end proof

end EtcdGrove
end Perennial
