/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/peerMembersHandler__ServeHTTP.lean` at etcd's
cluster contract (`etcdhttp.rcClusterOk`, `MembersDefs.lean`). (#85, 2026-12-04; DRAFT, not linked.) The members'
`Encode` (2026-12-05) goes by the encoding/json model's slice route (M1, `marshalElemsAt_slice`): each member of
`Members()` joined into one `Member` points-to (`ownMember_memRes`, by its nested structs' addresses being non-null)
is an element whose generated method writes its `memberEncB` (`es_elemPre`), and the response, that array and a
newline, meets the protocol's `/members` clause (`membersOk_sliceBytes`, `MembersBody.lean`).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.allowMethod
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.MembersDefs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Members
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Pipe
public import Spec.encoding.json.Codec.NewEncoder
public import Spec.encoding.json.Codec.Encoder__Encode_resp
public import Spec.encoding.json.Codec.marshalElems
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__JSONModelMarshalPtr
public import Proof.encoding.json.SliceMarshal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.MembersBody

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]
variable [encoding.json.EncoderRep GF]

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **A member at `l`, whole, encoding to `bs`**: its `Member` points-to (fields joined) and its URL slices'
elements, `json.Marshal` of them `bs`. What `JSONModelMarshalPtr` reads (`elemEnc`'s resource). -/
def etcdhttp.memRes (l : Loc) (bs : List w8) : IProp GF :=
  iprop(∃ (v : membership.Member) (ps cs : List GoString), ⌜membership.memberJson v ps cs = bs⌝ ∗
    l ↦ v ∗ v.RaftAttributes'.PeerURLs' ↦* ps ∗ v.Attributes'.ClientURLs' ↦* cs)

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- The member's generated method, called with `memRes l bs`, returns `bs` (`elemEnc`). -/
theorem etcdhttp.memRes_elemEnc
    (wp_method : membership.Member.JSONModelMarshalPtr.spec (GF := GF) (hG := hG)) (l : Loc) (bs : List w8) :
    ⊢ encoding.json.elemEnc (hG := hG) membership.Member.ty l bs (etcdhttp.memRes l bs) := by
  unfold encoding.json.elemEnc etcdhttp.memRes
  iintro !> %Φ ⟨%v, %ps, %cs, %Hbs, Hl, Hp, Hc⟩ HΦ
  wp_apply (wp_method l l (DFrac.own 1) v (DFrac.own 1) (DFrac.own 1) ps cs) $$ [$Hl $Hp $Hc]
    as %s ⟨Hs, Hcap, Hl, Hp, Hc⟩
  subst Hbs
  iapply HΦ $$ Hs Hcap
  iexists v, ps, cs
  iframe
  ipureintro; rfl

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **An owned member, whole** (`ownMember`'s fields joined into one `Member` points-to, by its nested structs'
addresses being non-null): its encoding is a member's `memberEncB`. -/
theorem etcdhttp.ownMember_memRes (m : Loc) : membership.ownMember (GF := GF) m ⊢
    ∃ (pn : Bool) (mm : apply.MemberM), ⌜m ≠ null⌝ ∗ etcdhttp.memRes m (membership.memberEncB pn mm) := by
  unfold membership.ownMember membership.memberIs etcdhttp.memRes
  iintro ⟨%id, ⟨%Hnn, %pu, %cu, %il, %nm, %pus, %cus, Hid, Hpu, Hil, Hnm, Hcu, Hps, Hcs⟩, %Hna⟩
  ihave %Hpl := ownSlice_len _ _ _ $$ Hps
  ihave %Hcl := ownSlice_len _ _ _ $$ Hcs
  have hp : pu = slice.nil → pus = [] := by
    intro h; subst h; exact List.eq_nil_of_length_eq_zero (by rw [Hpl.1]; rfl)
  have hc : cu = slice.nil → cus = [] := by
    intro h; subst h; exact List.eq_nil_of_length_eq_zero (by rw [Hcl.1]; rfl)
  iexists _, _
  isplitr
  · ipureintro; exact Hnn
  iexists (⟨id, ⟨pu, il⟩, ⟨nm, cu⟩⟩ : membership.Member), pus, cus
  isplitr
  · ipureintro
    exact membership.memberJson_eq_encB (⟨id, ⟨pu, il⟩, ⟨nm, cu⟩⟩ : membership.Member) pus cus hp hc
  iframe Hps Hcs
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe Hid
  isplitl [Hpu Hil]
  · iapply typedPointsto_combine _ _ _ Hna.1
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · isplitl [Hnm Hcu]
    · iapply typedPointsto_combine _ _ _ Hna.2
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    · ipureintro; trivial

/-- **`Members()`' members, whole**: each owned member joined into its `memRes`, its encoding a member's. -/
theorem etcdhttp.members_es (ms : List Loc) :
    ([∗list] m ∈ ms, membership.ownMember (GF := GF) m) ⊢
      ∃ es : List (Loc × List w8), ⌜es.map Prod.fst = ms ∧
          ∀ e ∈ es, ∃ (pn : Bool) (mm : apply.MemberM), e.2 = membership.memberEncB pn mm⌝ ∗
        [∗list] e ∈ es, ⌜e.1 ≠ null⌝ ∗ etcdhttp.memRes e.1 e.2 := by
  induction ms with
  | nil =>
    iintro _
    iexists []
    isplitr
    · ipureintro; simp
    · iempintro
  | cons m ms ih =>
    iintro ⟨Hm, Hms⟩
    ihave ⟨%pn, %mm, %Hnn, Hr⟩ := etcdhttp.ownMember_memRes m $$ Hm
    ihave ⟨%es, %Hes, Hes⟩ := ih $$ Hms
    iexists (m, membership.memberEncB pn mm) :: es
    isplitr
    · ipureintro
      refine ⟨by simp [Hes.1], ?_⟩
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨pn, mm, rfl⟩
      · exact Hes.2 e he
    · iframe
      ipureintro; exact Hnn

/-- The member resource of the `i`th element of `es` (`emp` past its end): the per-index resource of
`marshalElems`' spec. -/
def etcdhttp.memResAt (es : List (Loc × List w8)) (i : Nat) : IProp GF :=
  match es[i]? with
  | some e => etcdhttp.memRes e.1 e.2
  | none => iprop(emp)

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **Each member is an element of the slice route** (`elemPre`): non-nil, shallow, its method's contract. -/
theorem etcdhttp.es_elemPre
    (wp_method : membership.Member.JSONModelMarshalPtr.spec (GF := GF) (hG := hG))
    (es : List (Loc × List w8)) (hsh : ∀ e ∈ es, encoding.json.elemShallow e.2) :
    ([∗list] e ∈ es, ⌜e.1 ≠ null⌝ ∗ etcdhttp.memRes e.1 e.2) ⊢
      [∗list] i ↦ e ∈ es, encoding.json.elemPre (hG := hG) membership.Member.ty e.1 e.2
        (etcdhttp.memResAt es i) := by
  apply BigSepL.bigSepL_mono
  intro k x hk
  have hR : etcdhttp.memResAt (GF := GF) es k = etcdhttp.memRes x.1 x.2 := by
    simp [etcdhttp.memResAt, hk]
  rw [hR]
  unfold encoding.json.elemPre
  iintro ⟨%Hn, H⟩
  iright
  iframe H
  isplitr
  · ipureintro; exact ⟨Hn, hsh x (List.mem_of_getElem? hk)⟩
  · iapply (etcdhttp.memRes_elemEnc wp_method x.1 x.2)

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **The codec `Encode(ms)` is called at**: the slice `s` of the members `es`, each an element of the slice
route, given back for `Ψ` of the slice's encoding. (Decoding is not used.) -/
@[instance_reducible] def etcdhttp.membersEncJ (s : GoSlice) (es : List (Loc × List w8)) : models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ Ψ => iprop(s ↦* (es.map Prod.fst) ∗
      ([∗list] i ↦ e ∈ es, encoding.json.elemPre (hG := hG) membership.Member.ty e.1 e.2
        (etcdhttp.memResAt es i)) ∗
      ((s ↦* (es.map Prod.fst) ∗ [∗list] i ↦ e ∈ es, encoding.json.elemPre (hG := hG) membership.Member.ty
          e.1 e.2 (etcdhttp.memResAt es i)) -∗
        Ψ (some (encoding.json.sliceBytes s (es.map Prod.snd)))))
    dec := fun _ _ _ => iprop(False) }

set_option maxHeartbeats 4000000 in
theorem etcdhttp.peerMembersHandler.ServeHTTP.wp_proof
    (hAllow : etcdhttp.allowMethod.spec (GF := GF) (hG := hG))
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H)
    (hID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (hIDStr : types.ID.String.spec (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (hZapErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_NewEncoder : encoding.json.NewEncoder.spec (GF := GF) (hG := hG))
    (wp_Encode : encoding.json.Encoder.Encode_resp.spec (GF := GF) (hG := hG))
    (wp_marshalElems : encoding.json.marshalElems.spec (GF := GF) (hG := hG))
    (wp_method : membership.Member.JSONModelMarshalPtr.spec (GF := GF) (hG := hG)) :
    etcdhttp.peerMembersHandler.ServeHTTP.spec (GF := GF) (hG := hG) etcdhttp.rcClusterOk := by
  intro H a Rs hl hv wi r R γk rd Hproto Hhost
  iintro #Hpkg #Hhl #Hlg #Hcl #HR Htk Hbody Hw Hhd %Hfl HRs
  iunfold etcdhttp.rcClusterOk at Hcl
  icases Hcl with ⟨%l, %RM, %cid, %Hcl, #Hrc, #Hcid⟩
  rw [method_unfold (t := go.GoType.PointerType
    go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler.ty) (m := go!"ServeHTTP")]
  wp_pures
  iStructNamed Hhl
  wp_auto
  -- the protocol admits the handler's headers: canonical keys among `Allow`, `X-Etcd-Cluster-Id`, `Content-Type`
  have Hrh : ∀ hs, (∀ kv ∈ hs, kv.1 ∈ [go!"Allow", go!"X-Etcd-Cluster-Id", go!"Content-Type"]) →
      (H.proto a).rhdr R hs := fun hs h => Hproto.2.2.1 R hs h
  -- `if !allowMethod(w, r, "GET") { return }`
  wp_apply (hAllow H a wi r R γk rd [] go!"GET" (fun hm => ⟨Hproto.1 R γk _ hm (by decide),
      Hrh _ (by intro kv hkv; simp [http.hdrSet] at hkv; subst hkv; decide),
      http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil (by decide) (by decide)⟩))
    $$ [$HR $Hw $Hhd] as %ok Hok
  icases Hok with (⟨%Hok, Hw, Hhd⟩ | ⟨%Hok, Hw⟩)
  rotate_left
  · -- not a `GET`: `405`, returned
    rw [Hok.1]
    wp_auto
    iframe HRs
    unfold http.handlerDone; ileft; iexists _, _; iexact Hw
  rw [Hok.1]
  wp_auto
  -- `w.Header().Set("X-Etcd-Cluster-ID", h.cluster.ID().String())`
  ihave #Pmem : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  rw [Hcl]
  wp_auto
  wp_apply hID l cid $$ []
  · iframe #
  try wp_auto
  wp_apply hIDStr cid $$ [] as %sid %Hsid
  try wp_auto
  wp_apply hRespHeader (GoInterface.ok wi) wi [] rfl $$ [$Hhd] as %hm ⟨Hhm, Hhback⟩
  try wp_auto
  wp_apply hHeaderSet hm [] _ _ $$ [$Hhm] as Hhm
  ihave Hhd := Hhback $$ Hhm
  try wp_auto
  -- `if r.URL.Path != peerMembersPath { http.Error(w, "bad path", 400); return }`
  ihave #HR' := HR
  iunfold http.reqAt at HR'
  icases HR' with ⟨#HMeth, ⟨%u, #HU, #HUP⟩, -, -, #HB, %Hrdnn, -⟩
  wp_auto
  have Hhs1 : (H.proto a).rhdr R (http.hdrSet [] go!"X-Etcd-Cluster-ID" sid) ∧
      http.respHdrsOk (http.hdrSet [] go!"X-Etcd-Cluster-ID" sid) :=
    ⟨Hrh _ (by intro kv hkv; simp [http.hdrSet] at hkv; subst hkv; dsimp only; decide),
     http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil (by decide)
       (by rw [Hsid]; exact idStr_hdrValOk _)⟩
  wp_if_destruct
  · -- `ms := h.cluster.Members()`
    wp_apply hMembers l RM $$ [] as %msl ⟨%ms, Hms⟩
    · iframe #
    try wp_auto
    -- `w.Header().Set("Content-Type", "application/json")`
    wp_apply hRespHeader (GoInterface.ok wi) wi _ rfl $$ [$Hhd] as %hm2 ⟨Hhm, Hhback⟩
    try wp_auto
    wp_apply hHeaderSet hm2 _ _ _ $$ [$Hhm] as Hhm
    ihave Hhd := Hhback $$ Hhm
    try wp_auto
    -- `json.NewEncoder(w).Encode(ms)`: the slice route (#85 M1), each member through its method
    have Hhs2 : (H.proto a).rhdr R (http.hdrSet (http.hdrSet [] go!"X-Etcd-Cluster-ID" sid)
          go!"Content-Type" go!"application/json") ∧
        http.respHdrsOk (http.hdrSet (http.hdrSet [] go!"X-Etcd-Cluster-ID" sid)
          go!"Content-Type" go!"application/json") :=
      ⟨Hrh _ (by
          intro kv hkv
          simp only [http.hdrSet, List.mem_append, List.mem_filter, List.mem_singleton,
            List.filter_nil, List.nil_append] at hkv
          rcases hkv with ⟨rfl, _⟩ | rfl <;> (dsimp only; decide)),
       http.respHdrsOk_hdrSet _ _ _ Hhs1.2 (by decide) (by decide)⟩
    iunfold membership.membersAt at Hms
    icases Hms with ⟨Hsl, Hown⟩
    ihave ⟨%es, %Hes, Hel⟩ := etcdhttp.members_es ms $$ Hown
    obtain ⟨Hfst, Hencs⟩ := Hes
    subst Hfst
    ihave Hel := etcdhttp.es_elemPre wp_method es (fun e he => by
      obtain ⟨pn, mm, h⟩ := Hencs e he
      rw [h]; exact membership.memberEncB_shallow pn mm) $$ Hel
    have hok : membersBodyOk (encoding.json.sliceBytes msl (es.map Prod.snd) ++ [W8 10]) ∧
        membersElemsOk (encoding.json.sliceBytes msl (es.map Prod.snd) ++ [W8 10]) :=
      membersOk_sliceBytes msl (es.map Prod.snd) (by
      intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      exact Hencs x hx)
    ihave #Pjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
    · iPkgInit
    wp_apply wp_NewEncoder (GoInterface.ok wi) $$ [] as %enc Henc
    have hT : go.typeSetContains (go.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.ty)
        encoding.json.modelMarshalerPtr.ty = true := by go_type_set
    have h1 : go.typeSetContains
        (go.SliceType (go.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.ty))
        encoding.json.modelMarshalerPtr.ty = false := by go_type_set
    have h2 : go.typeSetContains
        (go.SliceType (go.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.ty))
        encoding.json.modelMarshaler.ty = false := by go_type_set
    wp_apply (wp_Encode (etcdhttp.membersEncJ msl es) (fun _ _ => (W64 0, W64 0)) enc _ H wi a R γk none []
        (fun o => iprop(⌜o = some (encoding.json.sliceBytes msl (es.map Prod.snd))⌝)))
      $$ [Henc Hw Hhd Hsl Hel] as %err Hret
    · iframe #
      isplitr
      · simp only [encoding.json.marshalVia, interface.mkOk, h1, h2, Bool.false_eq_true, ↓reduceIte]
        iright
        iapply (encoding.json.marshalElemsAt_slice wp_marshalElems (etcdhttp.membersEncJ msl es)
          go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.ty msl hT (fun Ψ => by
            unfold etcdhttp.membersEncJ; dsimp only
            iintro ⟨Hs, Hel, Hk⟩
            iexists DFrac.own 1, es, etcdhttp.memResAt es
            iframe))
        iexact Pjson
      iframe Henc Hw
      isplitl [Hhd]
      · simp only [http.hdrsReady]
        iexists _; iframe; ipureintro; exact Hhs2
      isplitl [Hsl Hel]
      · unfold etcdhttp.membersEncJ; dsimp only
        iframe
        iintro _
        ipureintro; rfl
      iintro %bs %Hbs
      isplitr
      · cases Hbs
        imodintro
        simp only [Option.getD_none, List.nil_append]
        iapply (Hproto.2.2.2 R γk _ Hok.2 Hif hok.1 hok.2)
      · ipureintro; exact Hbs
    icases Hret with (⟨%Herr, -, -, %Hn⟩ | ⟨%bs, %k, %Hk, Hw, %Hb, Herr⟩)
    · cases Hn
    iunfold http.errStrOk at Herr
    icases Herr with (%Hnil | ⟨%ei, %Hei, -⟩)
    · -- `Encode` returned nil
      subst Hnil
      wp_auto
      iframe HRs
      unfold http.handlerDone; ileft; iexists _, _; iexact Hw
    · -- the write failed: `h.lg.Warn("failed to encode membership members", zap.Error(err))`
      subst Hei
      wp_auto
      wp_apply hZapErr as %f -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      (try wp_auto)
      wp_apply hWarn hv.lg' _ _ $$ []
      · iframe #
      iframe HRs
      unfold http.handlerDone; ileft; iexists _, _; iexact Hw
  · -- not `/members`: `400`, returned
    wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply (Hproto.2.1 R γk (go!"bad path" ++ [W8 10]) (by assumption) (by decide)
          (versionsBodyOk_of_cons _ _ (by decide) (by decide)))
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists _; iframe; ipureintro; exact Hhs1
    try wp_auto
    iframe HRs
    unfold http.handlerDone; ileft; iexists _, _; iexact Hw

end proof

end EtcdGrove
end Perennial
