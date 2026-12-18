/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/readTx__RLock.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RLock
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas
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

theorem backend.readTx.RLock.wp_proofG : backend.readTx.RLock.specG (GF := GF) (hG := hG) := by
  intro G γ P W Pk Pr b rt qo
  wp_start as ⟨#Hb, #Hrt, Htok, Hopen⟩
  unfold rdTok
  icases Htok with ⟨%rt', #Hrt', Hmu, Hcr⟩
  icombine Hrt Hrt' gives %Heq
  subst Heq
  wp_auto
  wp_apply +noauto sync.RWMutex.wp_RLock $$ [$Hmu] as ⟨Hrl, HP⟩
  wp_pure
  unfold rtRes
  icases HP with ⟨%rd, %rv, %H, %L, HP⟩
  icases rtResAt_live γ P rt rd rv H L qo $$ [$HP $Hopen] with ⟨HP, Hopen, %Hnn⟩
  wp_auto
  iapply HΦ
  iframe
  iexists rd.rtx, rv
  unfold rtHeld rtHeldN
  iexists rd.nm
  iexists rt, rd, H, L
  iframe; iframe #
  ipureintro; exact ⟨rfl, Hnn, rfl⟩

theorem backend.readTx.RLock.wp_proof : backend.readTx.RLock.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b rt qo
  iintro %Φ ⟨#Hpkg, #Hb, #Hrt, Htok, Hopen⟩ HΦ
  iapply (backend.readTx.RLock.wp_proofG (fun _ => iprop(True)) γ P W Pk Pr b rt qo) $$ [Htok Hopen] HΦ
  iframe Hpkg Hrt Htok Hopen
  iapply isBackendG_of_true $$ Hb

theorem backend.readTx.RLock.wp_proofBare : backend.readTx.RLock.specBare (GF := GF) (hG := hG) := by
  intro γ P W Pk Pr b rt
  wp_start as ⟨#Hb, #Hrt, Htok⟩
  unfold rdTok
  icases Htok with ⟨%rt', #Hrt', Hmu, Hcr, Hbm⟩
  icombine Hrt Hrt' gives %Heq
  subst Heq
  wp_auto
  wp_apply +noauto sync.RWMutex.wp_RLock $$ [$Hmu] as ⟨Hrl, HP⟩
  wp_auto
  iapply HΦ
  unfold rtBare
  iexists rt
  iframe; iframe #

end proof

end EtcdGrove
end Perennial
