/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/getClusterFromRemotePeers.lean` (#85 imb leg P4, 2026-12-04):
the client `http.ClientGet_spec` (T1) takes is built here (`clientAt`, `redirLastOk` of the `CheckRedirect`
literal, over `ErrUseLastResponse`'s initializer, T0); each URL's answer is read (`http.ReadAll_resp_spec`, a prefix of an answer since #85 D1),
whose bytes, a prefix of an answer of a `membersOk` protocol, have no `null` member (`membersBodyOk_prefix`) and
elements the model decodes without getting stuck (`membersElemsOk_prefix`), so their decode (`UnmarshalMembers.spec`,
proved by `Proof/encoding/json/UnmarshalMembers.lean`) gives owned non-nil members, which `NewClusterFromMembers` takes.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getClusterFromRemotePeers
public import Spec.encoding.json.UnmarshalMembers
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewClusterFromMembers
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.IDFromString
public import Spec.fmt.Errorf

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
theorem getClusterFromRemotePeers.wp_proof
    (hGet : ∀ H : http.HttpNet GF, http.ClientGet_spec H)
    (hReadAll : ∀ H : http.HttpNet GF, http.ReadAll_resp_spec H)
    (hClose : ∀ H : http.HttpNet GF, http.RespClose_spec H)
    (hUnm : encoding.json.UnmarshalMembers.spec (GF := GF) (hG := hG))
    (hHdr : http.HeaderGetPtr_spec (GF := GF))
    (hID : types.IDFromString.spec (GF := GF) (hG := hG))
    (hNCFM : membership.NewClusterFromMembers.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    getClusterFromRemotePeers.spec (GF := GF) (hG := hG) := by
  intro H lg urls us tmo rt ti Hrt Hti Hus
  wp_start as ⟨#Hlg, #Hurls, #HRT, #Hprotos⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlg
  ihave #Hhttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Hjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hfpkg : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hhi := net.http.httpInit_access $$ Hhttp
  iunfold net.http.httpInit at Hhi
  iunfold EtcdGrove.errorsNewVar at Hhi
  icases Hhi with ⟨%xu, #Hxu, -⟩
  wp_auto
  rw [decide_eq_false Hlgnn]
  wp_auto
  wp_func_lits
  wp_auto
  -- the client: `clientAt`, its `CheckRedirect` etcd's (`redirLastOk`)
  ipersist «$r0»
  ipersist cc
  ipersist logerr
  ipersist lg
  ihave #Hcl : (∃ cr, http.clientAt «$r0_ptr» rt tmo cr ∗ http.redirLastOk cr : IProp GF) $$ []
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
  wp_func_lits
  wp_bind (App (App (Val (slice.forRange _)) _) _)
  iapply (wp_slice_for_range_ret go.string urls us DFrac.discard _
    (fun _ => iprop((∃ x : GoString, u_ptr ↦ x) ∗ «$res0_ptr» ↦ zero_val Loc ∗
      «$res1_ptr» ↦ GoInterface.nil ∗
      (∀ rcl err, (⌜err ≠ GoInterface.nil⌝ ∨
        ⌜err = GoInterface.nil ∧ rcl ≠ null⌝ ∗ ∃ cid ms mem, membership.clusterOwned rcl (W64 0) ms mem cid) -∗
        Φ (PairV #rcl #err))))) $$ Hurls [u «$res0» «$res1» HΦ]
  · iframe
  · imodintro
    iintro %i %x %hx ⟨⟨%x0, u⟩, «$res0», «$res1», HΦ⟩
    obtain ⟨a, rfl, hhost, hmok⟩ := Hus _ (List.mem_of_getElem? hx)
    wp_auto
    ihave #Hpa := Hprotos $$ %a %(List.mem_of_getElem? hx)
    wp_apply (hGet H «$r0_ptr» rt ti tmo cr a go!"/members" Hrt Hti hhost rfl
      (by unfold http.urlPathPlain; decide) (by decide)) $$ [] as %resp %err Hg
    · iframe #
    icases Hg with (⟨%Herr, #HerrS⟩ | ⟨%Hnil, %γk, %st, %rd, #Hra, #Hrw, Hrr, #Hrc⟩)
    · -- `Get` failed: `continue`
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei =>
        wp_auto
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
    wp_apply hReadAll H _ _ γk st $$ [$Hrr] as %bsl %berr ⟨%bbs, Hbsl, Hrr, #HberrS, #Hpfx⟩
    (try wp_auto)
    wp_apply hClose H _ ri _ γk st bbs rfl $$ [$Hrr] as %cerr -
    cases berr with
    | ok bei =>
      -- the read failed: `continue`
      wp_auto
      ileft
      isplitr
      · ipureintro; right; rfl
      iframe
    | nil =>
    wp_auto
    icases Hpfx with ⟨%w, %Hw, #Hresp⟩
    ihave %Hwok := (hmok _ γk st w rfl rfl) $$ Hresp
    wp_apply hUnm bsl bbs (DFrac.own 1) membs_ptr (membersElemsOk_prefix Hwok.2 Hw) $$ [Hbsl membs]
      as %uerr ⟨Hbsl, Hu⟩
    · iframe #; iframe
    icases Hu with (⟨%Huerr, %s0, Hm⟩ | ⟨%Huerr, %s, %ls, %mms, Hm, Hls, %Hnull, Hmems⟩)
    · -- the decode failed: `continue`
      cases uerr with
      | nil => exact absurd rfl Huerr
      | ok uei =>
        wp_auto
        ileft
        isplitr
        · ipureintro; right; rfl
        iframe
    subst Huerr
    wp_auto
    wp_apply hHdr _ rhm rhs _ $$ []
    · iframe #
    wp_apply hID _ $$ [] as %id %ierr ⟨#HierrS, %Hid⟩
    cases ierr with
    | ok iei =>
      -- no cluster id: `continue`
      wp_auto
      ileft
      isplitr
      · ipureintro; right; rfl
      iframe
    | nil =>
    wp_auto
    ihave %Hlen := ownSlice_len _ _ _ $$ Hls
    wp_if_destruct
    · -- members: the remote cluster
      have hnn : null ∉ ls := fun h => membersBodyOk_prefix Hwok.1 Hw (Hnull h)
      ihave Hown := membersOwned_of_nonNil ls mms hnn $$ Hmems
      imod ownSlice_persist $$ Hls with #Hls
      ihave Hopts := ownSlice_nil (V := GoFunc) (GF := GF) DFrac.discard
      wp_apply (hNCFM lg id s ls mms slice.nil) $$ [Hown Hopts] as %c ⟨%Hcnn, Hc⟩
      · iframe #; iframe
      (try wp_auto)
      iright
      iexists _
      isplitr
      · ipureintro; rfl
      wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; exact ⟨rfl, Hcnn⟩
      iexists _, _, _
      iexact Hc
    · -- no member: an error
      ihave Hnil := ownSlice_nil (V := GoInterface) (GF := GF) DFrac.discard
      wp_apply hErrorf _ slice.nil [] DFrac.discard $$ [Hnil] as %e -
      · iframe #; fmt_args_intro; itrivial
      (try wp_auto)
      iright
      iexists _
      isplitr
      · ipureintro; rfl
      wp_auto
      iapply HΦ
      ileft; ipureintro; exact fun h => by cases h
  iintro ⟨⟨%x0, u⟩, «$res0», «$res1», HΦ⟩
  wp_auto
  ihave Hnil := ownSlice_nil (V := GoInterface) (GF := GF) DFrac.discard
  wp_apply hErrorf _ slice.nil [] DFrac.discard $$ [Hnil] as %e -
  · iframe #; fmt_args_intro; itrivial
  (try wp_auto)
  iapply HΦ
  ileft; ipureintro; exact fun h => by cases h

end proof

end EtcdGrove
end Perennial
