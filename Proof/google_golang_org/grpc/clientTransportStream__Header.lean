/-
The proof of `grpc.clientTransportStream.Header`
(`Spec/google_golang_org/grpc/clientTransportStream__Header.lean`): `waitOnHeader`'s spec, then under
`s.mu` (as `TrailersOnly`'s proof) the caller's update at the state read: with a valid header, the
header map's read access for `metadata.MD.Copy.spec` (the value receiver), given back after the copy;
else the status's `Err()`, its body inline (`internal/status/status.go:122-127`: `Code()`, by
`Status.Code.wp_proofNil` for a `nil` status, else by the caller's `convStatusIs`; `&Error{s: s}` unless
`OK`).
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__Header
public import Spec.google_golang_org.grpc.clientTransportStream__waitOnHeader
public import Spec.google_golang_org.grpc.metadata.MD__Copy
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net go_etcd_io.etcd.cache.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

/-- `st.Err()` of a `nil` status: `nil` (`Code()` is `OK`). -/
private theorem wp_Status_Err_nil [google_golang_org.grpc.internal.status.Assumptions] :
    {{ (True : IProp GF) }}
      (App (Val (null @!! go.GoType.PointerType google_golang_org.grpc.internal.status.Status.ty @!!
        go!"Err")) (Val #()))
    {{ RET #(interface.nil : GoInterface); True }} := by
  wp_start
  (try wp_auto)
  wp_apply Status.Code.wp_proofNil
  (try wp_auto)
  iapply HΦ
  itrivial

/-- `st.Err()` of a status whose `Code()` is `c` (`convStatusIs`): `nil` if `c` is `OK`, else a fresh
`*status.Error` holding `st` (`internal/status/status.go:122-127`). -/
private theorem wp_Status_Err_conv [google_golang_org.grpc.internal.status.Assumptions]
    (st : Loc) (c : w32) (msg : GoString) :
    {{ convStatusIs (GF := GF) st c msg }}
      (App (Val (st @!! go.GoType.PointerType google_golang_org.grpc.internal.status.Status.ty @!!
        go!"Err")) (Val #()))
    {{ (e : GoInterface), RET #e; ⌜c = W32 0 ∧ e = interface.nil⌝ ∨ ∃ l : Loc, ⌜c ≠ W32 0 ∧
        e = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty) #l⌝ ∗
        l.[google_golang_org.grpc.internal.status.Error, go!"s"] ↦□ st }} := by
  wp_start as #Hcv
  iunfold convStatusIs at Hcv
  icases Hcv with ⟨#Hcode, -⟩
  (try wp_auto)
  wp_apply Hcode
  (try wp_auto)
  by_cases hc : c = W32 0
  · subst hc
    (try wp_auto)
    iapply HΦ
    ileft
    ipureintro; exact ⟨rfl, rfl⟩
  · rw [decide_eq_false hc]
    (try wp_auto)
    wp_alloc l as Hl
    iStructNamed Hl
    ipersist s
    (try wp_auto)
    iapply HΦ
    iright
    iexists l
    iframe s
    ipureintro; exact ⟨hc, rfl⟩

theorem grpc.clientTransportStream.Header.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_waitOnHeader : grpc.clientTransportStream.waitOnHeader.spec (GF := GF) (hG := hG))
    (wp_Copy : metadata.MD.Copy.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.Header.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I ci cd QH QE
  wp_start as ⟨#Hs, #Hctx, #Hrst, HU, HQ⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hmd : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata $$ []
  · iPkgInit
  ihave #HsH : (cliStreamH s cs Svc Pc fs κ ent γ E I : IProp GF) $$ []
  · iexact Hs
  iunfold cliStreamH at Hs
  icases Hs with ⟨%γc, %addrs, %ics, %dopts, %Ok, #Hcc, #Hconn, #Hctxf, #Hmeth, #Hmax, #Hrecv,
    #Hhch, #Hdch, #Hca, #Hcis, #Hq, #Hcore, #Hbh, #Hbd, #Hwmu, #Hmu⟩
  iunfold cliStateMu at Hmu
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_waitOnHeader s cs Svc Pc fs κ ent γ E I ci cd $$ [HU] as -
  · iframe #
    iexact HU
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold cliStateLk at HR
  icases HR with ⟨%σ, H1, H2, H3, H4, H5, H6, H7, H8, H9, Hch, HE⟩
  imod HQ $$ HE with HQ
  by_cases hb : (σ.hv && !σ.nh) = true
  · -- a valid header: its copy
    have hhv : σ.hv = true := by simp_all
    have hnh : σ.nh = false := by simp_all
    simp only [hb, ite_true]
    icases HQ with ⟨%m, %V, %dq, %dv, Hm, Hvs, Hback⟩
    (try wp_auto)
    rw [hhv, hnh]
    (try wp_auto)
    wp_apply (wp_Copy σ.hdr m dq V dv) $$ [$Hm $Hvs] as %out ⟨Hm, Hvs, Hout⟩
    imod Hback $$ Hm Hvs with ⟨HE, HQH⟩
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 Hch HE]
    · inext
      iunfold cliStateLk
      iexists σ
      simp only [hhv, hnh]
      iframe
    (try wp_auto)
    icases Hout with ⟨%m', Hout, %Hk, Hvals⟩
    iapply HΦ
    iexists σ
    simp only [hb, ite_true]
    isplitr
    · ipureintro; trivial
    iexists m, m', V
    iframe
    ipureintro; exact Hk
  · -- no valid header: the status's `Err()`
    have hb' : (σ.hv && !σ.nh) = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ite_false]
    icases HQ with ⟨HE, HQ⟩
    have hcase : σ.hv = false ∨ (σ.hv = true ∧ σ.nh = true) := by
      cases h1 : σ.hv <;> cases h2 : σ.nh <;> simp_all
    rcases hcase with h1 | ⟨h1, h2⟩
    all_goals
      rw [h1]
      (try rw [h2])
      (try wp_auto)
      icases HQ with (⟨%Hnull, HQE⟩ | ⟨%c, %msg, #Hcv, HQE⟩)
      · rw [Hnull]
        wp_apply wp_Status_Err_nil
        (try wp_auto)
        wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 Hch HE]
        · inext
          iunfold cliStateLk
          iexists σ
          (try rw [h1]); (try rw [h2]); rw [Hnull]
          dsimp only
          iframe
        (try wp_auto)
        iapply HΦ
        iexists σ
        simp only [hb', Bool.false_eq_true, ite_false]
        isplitr
        · ipureintro; trivial
        ileft
        iframe
        ipureintro; exact ⟨Hnull, trivial⟩
      · wp_apply (wp_Status_Err_conv σ.st c msg) $$ [$Hcv] as %e He
        (try wp_auto)
        wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 Hch HE]
        · inext
          iunfold cliStateLk
          iexists σ
          (try rw [h1]); (try rw [h2])
          dsimp only
          iframe
        (try wp_auto)
        iapply HΦ
        iexists σ
        simp only [hb', Bool.false_eq_true, ite_false]
        isplitr
        · ipureintro; trivial
        iright
        iexists c, msg
        iframe

end proof

end EtcdGrove
end Perennial
