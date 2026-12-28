/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/installLivezEndpoints.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.installLivezEndpoints
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.readCheck
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__Register
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__InstallHTTPEndpoints

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

attribute [-instance] pure_wp_slice_for_range

set_option maxHeartbeats 4000000 in
theorem etcdhttp.installLivezEndpoints.wp_proof
    (hRead : etcdhttp.readCheck.spec (GF := GF) (hG := hG))
    (hReg : etcdhttp.CheckRegistry.Register.spec (GF := GF) (hG := hG))
    (hInst : etcdhttp.CheckRegistry.InstallHTTPEndpoints.spec (GF := GF) (hG := hG)) :
    etcdhttp.installLivezEndpoints.spec (GF := GF) (hG := hG) := by
  intro _ _ _ H a lg mux s E ρ γr fl c γg nv regs hnot hproto
  wp_start as ⟨#Hlg, #Hs, Hmux⟩
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #Pauth : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := GoFunc)) as %mp Hm
  (try wp_auto)
  iStructNamed reg
  wp_apply hRead s E ρ γr fl true $$ [] as %f ⟨-, #Hf⟩
  · iframe #
  (try wp_auto)
  wp_apply hReg reg_ptr mp _ go!"serializable_read" f (DFrac.own 1) $$ [$checks $Hm] as ⟨checks, Hm⟩
  (try wp_auto)
  imod ownMap_persist _ _ _ $$ Hm with #Hm
  ipersist checkType
  ipersist checks
  have hk : ∀ k, ((<[go!"serializable_read" := f]> (∅ : GMap GoString GoFunc)) !! k).isSome →
      k = go!"serializable_read" := by
    intro k h
    by_cases e : go!"serializable_read" = k
    · exact e.symm
    · rw [GMap.lookup_insert_ne _ _ e] at h; simp at h
  wp_apply hInst H a (etcdhttp.healthCall s E γr c fl γg nv) (fun γk _ => etcdhttp.healthSure fl γk) reg_ptr mux lg go!"livez" _ regs
      (hnot go!"/livez" (by decide))
      (by intro k h; rw [hk k h]; exact hnot go!"/livez/serializable_read" (by decide))
      (etcdhttp.healthProtoOk_mono _ _ _ _ (fun γk b => etcdhttp.healthAll_sure fl _ γk b) (hproto go!"/livez" (by decide)))
      (by intro k h; rw [hk k h]; exact hproto go!"/livez/serializable_read" (by decide))
      $$ [$Hmux] as ⟨%hs, Hmux, %Hhs, #Hok⟩
  · iframe Hlg
    unfold etcdhttp.healthRegOk
    iexists mp
    iframe checkType checks Hm
    isplitr
    · ipureintro
      exact ⟨by decide, fun k h => by rw [hk k h]; decide⟩
    ihave #H0 := etcdhttp.healthChecksOk_empty (GF := GF) (etcdhttp.healthCall s E γr c fl γg nv) (fun γk _ => etcdhttp.healthSure fl γk)
    ihave #H1 := etcdhttp.healthChecksOk_insert _ _ _ go!"serializable_read" f $$ [$H0]
    · iapply etcdhttp.healthCheckOk_serializable fl s E γr c γg nv f
      iframe Perr Pauth Hf
    iunfold etcdhttp.healthChecksOk at H1
    iexact H1
  (try wp_auto)
  iapply HΦ
  iexists hs
  iframe Hmux Hok
  ipureintro
  intro p
  rw [Hhs p]
  constructor
  · rintro (h | ⟨k, h, e⟩)
    · subst h; decide
    · rw [hk k h] at e; subst e; decide
  · intro h
    simp only [etcdhttp.livezPaths, List.mem_cons, List.not_mem_nil, _root_.or_false] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨go!"serializable_read", by rw [GMap.lookup_insert]; rfl, h⟩

end proof

end EtcdGrove
end Perennial
