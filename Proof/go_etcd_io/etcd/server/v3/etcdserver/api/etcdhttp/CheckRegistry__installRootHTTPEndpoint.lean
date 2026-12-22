/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/CheckRegistry__installRootHTTPEndpoint.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__installRootHTTPEndpoint
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.getQuerySet
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.listToStringSet
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.filterCheckList
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__RootPath
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__runHealthChecks
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newHealthHandler

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- One registered `HandlerFunc`. -/
private theorem regsOk_one (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (pat : GoString) (f : GoFunc) :
    (□ ∀ pats : List GoString, http.handlerFnFor H a Rs pats pat f) ⊢
      etcdhttp.healthRegsOk H a Rs [(pat, interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f)] := by
  unfold etcdhttp.healthRegsOk
  iintro #Hf !> %reg %hreg %pats
  rw [List.mem_singleton] at hreg
  subst hreg
  iapply http.handlerFor_HandlerFunc
  iapply Hf

theorem etcdhttp.CheckRegistry.installRootHTTPEndpoint.wp_proof
    (hHdl : http.Handle_spec (GF := GF))
    (hCtx : http.ReqContextCtx_spec (GF := GF))
    (hQS : etcdhttp.getQuerySet.spec (GF := GF) (hG := hG))
    (hSet : etcdhttp.listToStringSet.spec (GF := GF) (hG := hG))
    (hFilter : etcdhttp.filterCheckList.spec (GF := GF) (hG := hG))
    (hRoot : etcdhttp.CheckRegistry.RootPath.spec (GF := GF) (hG := hG))
    (hRun : etcdhttp.CheckRegistry.runHealthChecks.spec (GF := GF) (hG := hG))
    (hNew : etcdhttp.newHealthHandler.spec (GF := GF) (hG := hG)) :
    etcdhttp.CheckRegistry.installRootHTTPEndpoint.spec (GF := GF) (hG := hG) := by
  intro _ _ _ H a Rs V reg mux lg ct m regs sl ks hks hnot hproto
  wp_start as ⟨#Hlg, #Hreg, #Hsl, Hmux⟩
  unfold http.Handle_spec at hHdl
  unfold http.ReqContextCtx_spec at hCtx
  ihave #Hreg' := Hreg
  iunfold etcdhttp.healthRegOk at Hreg'
  icases Hreg' with ⟨%mp, #Hct, -, -, %Hnames, -⟩
  obtain ⟨Hctok, -⟩ := Hnames
  wp_auto
  ipersist reg
  ipersist lg
  ipersist checks
  wp_apply hRoot reg ct DFrac.discard $$ [] as -
  · iframe #
  (try wp_auto)
  wp_apply hRoot reg ct DFrac.discard $$ [] as -
  · iframe #
  (try wp_auto)
  wp_apply hNew H a Rs (fun γk => etcdhttp.healthAll (V γk) (· ∈ ks)) _ (etcdhttp.healthRoot ct) lg _
    (Hctok.last _) hproto $$ [] as %f ⟨%Hf, #Hh⟩
  · iframe Hlg
    unfold etcdhttp.healthFnOk
    iintro !> %γk %r %R %rd %Φ' #HR HRs HΦ'
    wp_auto
    wp_apply hQS r R rd go!"exclude" $$ [] as %em Hem
    · iframe #
    (try wp_auto)
    wp_apply hSet sl ks DFrac.discard $$ [] as %cm %cs ⟨-, Hcm, %Hcs⟩
    · iframe #
    (try wp_auto)
    wp_apply hFilter lg cm em cs _ _ $$ [$Hcm $Hem] as %fl %fs ⟨-, -, Hfl, %Hfs⟩
    (try wp_auto)
    wp_apply hCtx r R rd $$ [] as %ctx #Hctx
    · iframe #
    (try wp_auto)
    have hmem : ∀ k, k ∈ fs ↔ k ∈ ks := fun k => (Hfs.2 k).trans (Hcs k)
    have hS : (fun k => k ∈ fs) = (fun k => k ∈ ks) := funext fun k => propext (hmem k)
    wp_apply hRun Rs V γk reg ct m ctx fl fs _ (fun k hk => hks k ((hmem k).1 hk)) $$ [$Hfl $HRs] as %h ⟨-, HRs, #Hv⟩
    · iframe #
    (try wp_auto)
    rw [hS]
    iapply HΦ' $$ HRs Hv
  (try wp_auto)
  wp_apply hHdl mux regs (etcdhttp.healthRoot ct) _ $$ [$Hmux] as Hmux
  · ipureintro
    exact ⟨etcdhttp.healthRoot_lit Hctok, http.handlerRegOk_func f Hf, hnot⟩
  (try wp_auto)
  iapply HΦ
  iexists _
  iframe Hmux
  iapply regsOk_one $$ Hh

end proof

end EtcdGrove
end Perennial
