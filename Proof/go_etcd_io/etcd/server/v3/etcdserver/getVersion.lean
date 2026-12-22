/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/getVersion.lean` (#102 item 11, 2026-12-22), after
`getClusterFromRemotePeers.lean`'s: the client is `http.ClientGet_spec`'s (`clientAt`, `redirLastOk`); each URL's answer is
read (`http.ReadAll_resp_spec`: a prefix of a member's `/version` answer) and decoded
(`encoding.json.UnmarshalVersionsPtr.spec`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getVersion
public import Spec.encoding.json.UnmarshalVersionsPtr
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section loop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A range loop over a slice the loop only reads, whose body may `continue` or `return`**
(`getRemotePeerURLs.lean`'s `wp_slice_for_range_roc`, with a body that may also return). -/
private theorem wp_slice_for_range_ret {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac) (body : GoFunc)
    (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, (⌜bv = executeVal ∨ bv = continueVal⌝ ∗ P (i + 1)) ∨
                 (∃ v, ⌜bv = returnVal v⌝ ∗ Φ (returnVal v)) }}) -∗
    (P vs.length -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP)
    iintro %bv Hbv
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ vs.length := hj
    icases Hbv with (⟨%hbv, HP⟩ | ⟨%v, %hbv, HΦr⟩)
    · rcases hbv with hbv | hbv <;> subst hbv
      · iapply wp_for_post_do
        wp_auto
        iframe
        iexists (j + 1)
        rw [hw]
        iframe
        ipureintro; exact hj1
      · iapply wp_for_post_continue
        wp_auto
        iframe
        iexists (j + 1)
        rw [hw]
        iframe
        ipureintro; exact hj1
    · subst hbv
      iapply wp_for_post_return
      iexact HΦr
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP

end loop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
attribute [-instance] pure_wp_slice_for_range in
theorem getVersion.wp_proof
    (hGet : ∀ H : http.HttpNet GF, http.ClientGet_spec H)
    (hReadAll : ∀ H : http.HttpNet GF, http.ReadAll_resp_spec H)
    (hClose : ∀ H : http.HttpNet GF, http.RespClose_spec H)
    (hUnm : encoding.json.UnmarshalVersionsPtr.spec (GF := GF) (hG := hG))
    (hID : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG)) :
    getVersion.spec (GF := GF) (hG := hG) := by
  intro lg m M rt tmo
  wp_start as ⟨#Hlg, Hm, #Hrt, #Hpeers⟩
  ihave #Hhttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Hjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave #Hstrs : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  iunfold transport.peerRtOk at Hrt
  icases Hrt with ⟨%tr, %Hrt, #HRT⟩
  subst Hrt
  iunfold membership.memberOwnV at Hm
  icases Hm with ⟨%Hmnn, %pu, %cu, Hid, Hpu, -, -, -, Hpus, -⟩
  imod ownSlice_persist $$ Hpus with #Hpus
  ihave #Hhi := net.http.httpInit_access $$ Hhttp
  iunfold net.http.httpInit at Hhi
  iunfold EtcdGrove.errorsNewVar at Hhi
  icases Hhi with ⟨%xu, #Hxu, -⟩
  wp_auto
  try wp_func_lits
  try wp_auto
  ipersist «$r0»
  ipersist cc
  ipersist lg
  ipersist m
  ipersist Hid
  ihave HΦ : iprop(∀ vp err, verAnswer vp -∗ Φ (PairV #vp #err)) $$ [HΦ]
  · iintro %vp %err Ha
    iapply HΦ
    iframe Ha
    iexact Hid
  ihave #Hcl : (∃ cr, http.clientAt «$r0_ptr» (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #tr) tmo cr ∗ http.redirLastOk cr : IProp GF) $$ []
  · iexists _
    isplitl
    · iunfold http.clientAt
      iexact «$r0»
    · iunfold http.redirLastOk
      imodintro
      iintro %r %via %Φr HΦr
      wp_auto
      iapply HΦr
      iexact Hxu
  icases Hcl with ⟨%cr, #Hcli, #Hredir⟩
  try wp_func_lits
  wp_bind (App (App (Val (slice.forRange _)) _) _)
  iapply (wp_slice_for_range_ret go.string pu M.peerURLs DFrac.discard _
    (fun _ => iprop((∃ x : GoString, u_ptr ↦ x) ∗ (∃ r : Loc, resp_ptr ↦ r) ∗ (∃ e : GoInterface, err_ptr ↦ e) ∗
      «$res0_ptr» ↦ zero_val Loc ∗ «$res1_ptr» ↦ GoInterface.nil ∗
      (∀ vp err, verAnswer vp -∗ Φ (PairV #vp #err))))) $$ Hpus [u resp err «$res0» «$res1» HΦ]
  · iframe
  · imodintro
    iintro %i %x %hx ⟨⟨%x0, u⟩, ⟨%r0, resp⟩, ⟨%e0, err⟩, «$res0», «$res1», HΦ⟩
    ihave #Hpe := Hpeers $$ %x %(List.mem_of_getElem? hx)
    iunfold verPeerOk at Hpe
    icases Hpe with ⟨%a, %P, %Ha, #Hpa⟩
    obtain ⟨rfl, hhost, hans⟩ := Ha
    wp_auto
    wp_apply (hGet ⟨fun _ => P⟩ «$r0_ptr» _
      ⟨go.GoType.PointerType _root_.Perennial.net.http.Transport.ty, #tr⟩ tmo cr a go!"/version" rfl rfl hhost rfl
      (by unfold http.urlPathPlain; decide) (by decide)) $$ [] as %resp %err Hg
    · iframe #
      ihave #HRT' := HRT $$ %(⟨fun _ => P⟩ : http.HttpNet GF)
      iExactEq HRT'; rfl
    icases Hg with (⟨%Herr, #HerrS⟩ | ⟨%Hnil, %γk, %st, %rd, #Hra, #Hrw, Hrr, #Hrc⟩)
    · -- `Get` failed: `continue`
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei =>
        wp_auto
        wp_apply hZS as %f0 -
        wp_apply hID _ _ _ $$ [] as %ids -
        · iframe #
        wp_apply hZS as %f1 -
        wp_apply hZE as %f2 -
        wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2])
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        wp_auto
        wp_apply (hWarn lg _ _) $$ []
        · iframe #
        ileft
        isplitr
        · ipureintro; right; rfl
        iframe
    subst Hnil
    wp_auto
    iunfold http.respAt at Hra
    icases Hra with ⟨#HSC, ⟨%rhm, %rhs, #HRH, #Hrhs, %Hrhd⟩, #HBody, %Hrdnn⟩
    cases rd with
    | nil => exact absurd rfl Hrdnn
    | ok ri =>
    wp_auto
    wp_apply hReadAll ⟨fun _ => P⟩ _ _ γk st $$ [$Hrr] as %bsl %berr ⟨%bbs, Hbsl, Hrr, #HberrS, #Hpfx⟩
    (try wp_auto)
    wp_apply hClose ⟨fun _ => P⟩ _ ri _ γk st bbs rfl $$ [$Hrr] as %cerr -
    cases berr with
    | ok bei =>
      -- the read failed: `continue`
      wp_auto
      wp_apply hZS as %f0 -
      wp_apply hID _ _ _ $$ [] as %ids -
      · iframe #
      wp_apply hZS as %f1 -
      wp_apply hZE as %f2 -
      wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2])
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      wp_auto
      wp_apply (hWarn lg _ _) $$ []
      · iframe #
      ileft
      isplitr
      · ipureintro; right; rfl
      iframe
    | nil =>
    wp_auto
    icases Hpfx with ⟨%w, %Hw, #Hresp⟩
    ihave %Hwok := (hans a γk st w) $$ Hresp
    wp_apply hUnm bsl (DFrac.own 1) bbs vers_ptr $$ [Hbsl vers] as %uerr ⟨Hbsl, %v, Hv, %Hdec⟩
    · iframe #; iframe
    cases uerr with
    | ok uei =>
      -- the decode failed: `continue`
      wp_auto
      wp_apply hZS as %f0 -
      wp_apply hID _ _ _ $$ [] as %ids -
      · iframe #
      wp_apply hZS as %f1 -
      wp_apply hZE as %f2 -
      wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2])
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      wp_auto
      wp_apply (hWarn lg _ _) $$ []
      · iframe #
      ileft
      isplitr
      · ipureintro; right; rfl
      iframe
    | nil =>
    wp_auto
    iright
    iexists _
    isplitr
    · ipureintro; rfl
    wp_auto
    iapply HΦ
    iunfold verAnswer
    iright
    iexists v
    iframe Hv
    ipureintro; exact version.serverStrOk_of_decoded (Hdec rfl w Hw Hwok)
  iintro ⟨⟨%x0, u⟩, ⟨%r0, resp⟩, ⟨%e0, err⟩, «$res0», «$res1», HΦ⟩
  wp_auto
  iapply HΦ
  iunfold verAnswer
  ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
