/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/readTx__RUnlock.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RUnlock
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.readTx.RUnlock.wp_proofG : backend.readTx.RUnlock.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pr b rt rtx rv
  wp_start as ⟨#Hb, #Hrt, Hh⟩
  unfold rtHeld rtHeldN
  icases Hh with ⟨%nm, %rt', %rd, %H, %L, #Hrt', Hrl, HP, %Hrtx, Hcr⟩
  icombine Hrt Hrt' gives %Heq
  subst Heq
  wp_auto
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hrl HP] as Hmu
  · inext; unfold rtRes; iexists rd, rv, H, L; iexact HP
  iapply HΦ
  unfold rdTok
  iexists rt
  iframe; iframe #

theorem backend.readTx.RUnlock.wp_proof : backend.readTx.RUnlock.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b rt rtx rv
  iintro %Φ ⟨#Hpkg, #Hb, #Hrt, Hh⟩ HΦ
  iapply (backend.readTx.RUnlock.wp_proofG (fun _ => iprop(True)) γ P W Pk Pr b rt rtx rv) $$ [Hh] HΦ
  iframe Hpkg Hrt Hh
  iapply isBackendG_of_true $$ Hb


theorem backend.readTx.RUnlock.wp_proofBare : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b rt
  wp_start as ⟨#Hb, #Hrt, Hh⟩
  unfold rtBare
  icases Hh with ⟨%rt', #Hrt', Hrl, HP, Hcr, Hbm⟩
  icombine Hrt Hrt' gives %Heq
  subst Heq
  wp_auto
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hrl $HP] as Hmu
  iapply HΦ
  unfold rdTok
  iexists rt
  iframe; iframe #

end proof

end EtcdGrove
end Perennial
