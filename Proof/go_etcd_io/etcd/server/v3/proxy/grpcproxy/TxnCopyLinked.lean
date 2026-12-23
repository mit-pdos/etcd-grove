/- The proxy shallow-copies top-level Range requests. Keep the struct intact
   from decoding to the copy, including the two protobuf runtime fields. -/
module
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnDecodeStateLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnCopy
@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std EtcdPb go_etcd_io.etcd.api.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

private theorem keepRange (r : Loc) (c : RangeReqC) (E : CoPset) :
    rangeReqDecC (GF := GF) r c ⊢ |={E}=>
      rangeReqAt r (rangeReqToM c) ∗ ∃ v : etcdserverpb.RangeRequest, r ↦□ v ∗
        v.unknownFields' ↦*□ c.uf ∗ ⌜ufWire rangeReqSchema c.uf⌝ := by
  unfold rangeReqDecC rangeReqOwnV rangeReqAt
  iintro ⟨%v, Hr, ⟨⟨%dk, Hk⟩, ⟨%de, He⟩, ⟨%du, Hu⟩, %hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hr with ⟨Hr, %hr⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hr with #Hr
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ He with #He
  imod ownSlice_persist _ _ _ $$ Hu with #Hu
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,huf⟩ := hv
  imodintro
  isplitr
  · isplitl []
    · ipureintro; exact hr
    iexists v.Key', v.RangeEnd', c.key, c.rangeEnd, v.Revision', v.Limit',
      v.SortOrder', v.SortTarget', v.Serializable', v.KeysOnly', v.CountOnly',
      v.MinModRevision', v.MaxModRevision', v.MinCreateRevision', v.MaxCreateRevision'
    iStructNamed Hr
    iframe Key RangeEnd Hk He Revision Limit SortOrder SortTarget Serializable KeysOnly CountOnly
      MinModRevision MaxModRevision MinCreateRevision MaxCreateRevision
    ipureintro
    rw [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
    rfl
  iexists v
  iframe Hr Hu
  ipureintro; exact huf


variable [go_etcd_io.etcd.client.v3.Assumptions]

private theorem keepOp (p : Loc) (c : ReqOpC) (n : Nat) (E : CoPset)
    (hu : reqOpUfOk c) (hw : reqOpWireOk c) (hd : reqOpDepth c ≤ n) :
    reqOpDecSt (GF := GF) p c ⊢ |={E}=> requestAt n p (reqOpWire c) ∗ copyAt p (reqOpWire c) := by
  by_cases h : ∃ r, c.req = some (.range r)
  · obtain ⟨r, he⟩ := h
    rcases c with ⟨o, uf⟩
    change o = _ at he
    subst o
    simp only [reqOpDecSt, reqOpUDec, reqOpWire, copyAt, requestAt, requestWith]
    iintro ⟨%v, Hp, ⟨%w, %q, %hiv, Hw, Hq⟩, -, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hp with ⟨Hp, %hp⟩
    rcases v with ⟨st, iv, us, sc⟩
    simp only at hiv
    obtain ⟨rfl, -⟩ := hiv
    iStructNamed Hp
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Request with #HR
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hw with #HW
    ihave Hdec := rangeReqDecSt_dec q r ((reqOpUUfOk_range r).1 ((reqOpUfOk_iff _).1 hu).2) $$ Hq
    imod keepRange q r E $$ Hdec with ⟨#Hq, %v, #Hv, #Hu, %huf⟩
    imodintro
    isplitr
    · imodintro
      isplitl []
      · ipureintro; exact hp
      iexists w, q
      iframe HR HW Hq
    imodintro
    iintro %w' %q' #HR' #HW'
    ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
    obtain ⟨-, he'⟩ := mkOk_inj (sem := sem) he
    subst w'
    ihave %heq := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst q'
    iexists v, r.uf
    iframe Hv Hu
    ipureintro; exact huf
  · iintro H
    imod reqOpDecSt_freezeNil p E c hu $$ H with ⟨#H, -⟩
    imodintro
    isplitr
    · iapply reqOpRoC_requestAt p c n hw hd; iexact H
    rcases c with ⟨o, uf⟩
    cases o with
    | none => simp only [reqOpWire, copyAt]; itrivial
    | some o =>
      cases o <;> simp only [reqOpWire, copyAt] <;> first | itrivial | exact (h ⟨_,rfl⟩).elim


local instance atEach_persistent {A : Type} (P : Loc → A → IProp GF) (ps : List Loc) (xs : List A) :
    Persistent (atEach P ps xs) := by unfold atEach; infer_instance

private theorem keepOps (n : Nat) (E : CoPset) :
    ∀ (ps : List Loc) (cs : List ReqOpC), (∀ c ∈ cs, reqOpUfOk c) →
      reqOpsWireOk cs → reqOpsDepth cs ≤ n →
      reqOpsDecSt (GF := GF) ps cs ⊢ |={E}=>
        atEach (requestAt n) ps (reqOpsWire cs) ∗ atEach copyAt ps (reqOpsWire cs)
  | [], [], _, _, _ => by
    simp only [reqOpsWire, atEach]
    iintro -
    imodintro
    isplitr
    all_goals
      isplitl []
      · ipureintro; rfl
      imodintro
      iintro %i %q %x %hq
      simp at hq
  | p :: ps, c :: cs, hu, hw, hd => by
    simp only [reqOpsDepth] at hd
    simp only [reqOpsWireOk] at hw
    simp only [reqOpsDecSt, reqOpsWire]
    iintro ⟨H, Hs⟩
    imod keepOp p c n E (reqOpsUfOk_cons hu).1 hw.1 (by omega) $$ H with ⟨#Hr, #Hc⟩
    imod keepOps n E ps cs (reqOpsUfOk_cons hu).2 hw.2 (by omega) $$ Hs with ⟨Hrs, Hcs⟩
    iunfold atEach at Hrs
    iunfold atEach at Hcs
    icases Hrs with ⟨%hlen, #Hrs⟩
    icases Hcs with ⟨-, #Hcs⟩
    unfold atEach
    imodintro
    isplitr
    all_goals
      isplitl []
      · ipureintro; simp [hlen]
      imodintro
      iintro %i %q %x %hq %hx
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq hx
        subst q; subst x
        first | iexact Hr | iexact Hc
      | succ i =>
        first
        | iapply Hrs $$ %i %q %x %(by simpa using hq) %(by simpa using hx)
        | iapply Hcs $$ %i %q %x %(by simpa using hq) %(by simpa using hx)
  | [], _ :: _, _, _, _ => by simp only [reqOpsDecSt]; iintro %h; exact h.elim
  | _ :: _, [], _, _, _ => by simp only [reqOpsDecSt]; iintro %h; exact h.elim


theorem txnReqDecSt_copies (l : Loc) (t : TxnReqC) (E : CoPset)
    (hu : txnReqUfOk t) (hw : txnWireOk t) :
    txnReqDecSt (GF := GF) l t ⊢ |={E}=>
      txnAt (txnReqDepth t) l (txnWire t).cmps (txnWire t).thenOps (txnWire t).elseOps ∗
      copiesAt l (txnWire t).thenOps (txnWire t).elseOps := by
  rcases t with ⟨cs, ss, fs, uf⟩
  have hu' := (txnReqUfOk_iff _).1 hu
  simp only [txnWireOk] at hw
  simp only [txnReqDecSt, txnWire]
  generalize hd : txnReqDepth (.mk cs ss fs uf) = d
  simp only [txnReqDepth] at hd
  cases d with
  | zero => omega
  | succ n =>
    iintro ⟨%v, Hl, ⟨%ps1, HS1, -, H1s⟩, ⟨%ps2, HS2, -, H2s⟩, ⟨%ps3, HS3, -, H3s⟩, -, -⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %hl⟩
    iStructNamed Hl
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Compare with #F1
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Success with #F2
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Failure with #F3
    imod ownSlice_persist _ _ _ $$ HS1 with #HS1
    imod ownSlice_persist _ _ _ $$ HS2 with #HS2
    imod ownSlice_persist _ _ _ $$ HS3 with #HS3
    imod cmpsDec_freezeNil ps1 E cs hu'.2.1 $$ H1s with ⟨#HC, -⟩
    imod keepOps n E ps2 ss hu'.2.2.1 hw.2.1 (by omega) $$ H2s with ⟨#HT, #CT⟩
    imod keepOps n E ps3 fs hu'.2.2.2 hw.2.2 (by omega) $$ H3s with ⟨#HF, #CF⟩
    imodintro
    isplitr
    · simp only [txnAt]
      imodintro
      isplitl []
      · ipureintro; exact hl
      iexists v.Compare', v.Success', v.Failure', ps1, ps2, ps3
      iframe F1 F2 F3 HS1 HS2 HS3 HT HF
      iapply cmpsRoC_atEach ps1 cs hw.1; iexact HC
    unfold copiesAt
    imodintro
    iintro %ok %sl %qs #Hsl #Hqs
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ F3 Hsl
      subst sl
      ihave %heq := ownSlice_agree _ _ _ _ _ $$ HS3 Hqs
      subst qs
      iexact CF
    · ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ F2 Hsl
      subst sl
      ihave %heq := ownSlice_agree _ _ _ _ _ $$ HS2 Hqs
      subst qs
      iexact CT


/-- The proxy needs the transaction's wire model for forwarding and whole
range structs for cache insertion. Obtain both before exposing the request
to any code that could update the protobuf runtime fields. -/
theorem wp_proto_Unmarshal_proxyTxn [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
    [models_lab.pbcodec.Assumptions] [google_golang_org.protobuf.proto.Assumptions]
    (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8) (m : TxnModel) (c : TxnReqC)
    (he : txnReqEncU m bs) (hd : txnReqDecodeC bs = some c) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ b ↦*{dq} bs ∗
        l ↦ (zero_val etcdserverpb.TxnRequest) }}
      (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l)))
    {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
        ⌜err = GoInterface.nil ∧ txnReqUfNil c ∧ txnWireOk c ∧ (txnWire c).toModel = m⌝ ∗
        txnAt (txnReqDepth c) l (txnWire c).cmps (txnWire c).thenOps (txnWire c).elseOps ∗
        copiesAt l (txnWire c).thenOps (txnWire c).elseOps }} := by
  have hf := txnReqEncU_wire he hd
  wp_start_folded as ⟨Hb, Hl⟩
  iapply wp_fupd
  wp_apply (proto.Unmarshal.wp_proofDecSt l b dq bs c hd) $$ [$Hb $Hl] as %err ⟨Hb, %herr, Hst⟩
  imod txnReqDecSt_copies l c ⊤ (txnReqDecodeC_valid hd) hf.2.1 $$ Hst with H
  imodintro
  iapply HΦ
  iframe Hb H
  ipureintro; exact ⟨herr, hf⟩

end Perennial.EtcdGrove.grpcproxy
