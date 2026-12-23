/- The cursor left on the sole entry of a top-level bucket before deleting it.
The old page may still have count one when the live leaf node has count zero.
In either case the next move has no later entry. -/
module

public import Proof.go_etcd_io.bbolt.Link
public import Proof.go_etcd_io.bbolt.SingleLeafLinked
public import Proof.go_etcd_io.bbolt.Read.WFirstTop
import all Spec.go_etcd_io.bbolt.Api

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.bbolt

open Fs Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

variable [GooseExts]

namespace Sole

omit [GooseExts] in
private theorem root_entries (T : TxView) (n : GoString) (m m' : BktData)
    (hm : T.cur !! n = some m) : rootCurEnts (T.setBkt n m').cur = rootCurEnts T.cur := by
  apply Ents.sorted_ext _ _ (Ents.rootCurEnts_sorted _) (Ents.rootCurEnts_sorted _)
  intro x
  rw [Ents.mem_rootCurEnts, Ents.mem_rootCurEnts]
  by_cases h : n = x.1
  · subst n; simp [TxView.setBkt, hm]
  · simp [TxView.setBkt, GMap.lookup_insert_eq_iff, h]

omit [GooseExts] in
private theorem empty_entries (m : BktData) (e : BoltEnt) (he : bktEnts m = [e]) :
    bktEnts (m.delete e.1) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  rw [Ents.mem_bktEnts, GMap.lookup_delete_iff] at hx
  split at hx
  · contradiction
  · rename_i h
    have hh := (Ents.mem_bktEnts m x).mpr hx
    rw [he, List.mem_singleton] at hh
    subst x; contradiction

private theorem cnt (v : View) (rt : Nat) (x : elemRef) (e : BoltEnt) :
    leafCnt v [e] [rt] [x] = 1 := by
  simp [leafCnt, entsIn, pathBnd, pathBndFrom, keyIn, keyGe, keyLt]

private theorem single (nl : Loc → Option (Loc × Nat)) (v : View) (b : Loc) (rt : Nat)
    (ipg : List w8) (els : List elemRef) (e : BoltEnt)
    (hr : ∀ pg, v.pages !! rt = some pg → pageFlags pg ≠ branchPageFlag)
    (h : wCurAt false nl v [e] b rt ipg els (some 0)) :
    ∃ x, els = [x] ∧ sPathR nl v b rt [x] [rt] ∧ sLeafOK false v ipg [e] [rt] [x] ∧
      0 ≤ sint.Z x.index' := by
  obtain ⟨pids, hp, hl, hs⟩ := h
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hp.1
  have hp0 : pids[0]? = some rt := by rw [← List.head?_eq_getElem?]; exact hp.2.2.1
  have hlen := hp.2.1
  have hnil : xs = [] := by
    apply Classical.byContradiction; intro hne
    obtain ⟨pg, hpg, hf, -⟩ := (hp.2.2.2 0 x rt (by simp) hp0).2.2.1 (by
      cases xs <;> simp_all)
    exact hr pg hpg hf
  subst xs
  have hpids : pids = [rt] := by
    match pids, hlen with
    | [p], _ => simp at hp0; exact congrArg (fun y => [y]) hp0
  subst pids
  refine ⟨x, rfl, hp, hl, ?_⟩
  rcases hs with ⟨hli, -⟩ | ⟨⟨-, y, hy, hi⟩, -⟩
  · rw [cnt] at hli
    have : x.index'.toNat < 1 := hli
    word
  · simp at hy
    subst y
    rw [cnt] at hi
    rcases hi with hi | ⟨h0, -⟩
    · rw [hi]; decide
    · contradiction

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.bbolt.Assumptions]

/-- The old page and the live node need different count arguments. -/
private theorem countAfterDelete (K : BC) (tx : Loc) (r : TxReg) (q : Qp) (X : WX)
    (n : GoString) (bl : Loc) (rt : Nat) (ipg : List w8) (nl : Loc → Option (Loc × Nat))
    (x : elemRef) (e : BoltEnt) (ptr : Loc) (hc : wCurCtx X (.bkt n) bl rt)
    (hp : sPathR nl X.v bl rt [x] [rt]) (hlo : sLeafOK false X.v ipg [e] [rt] [x])
    (he : wEs X (.bkt n) = []) :
    {{ wtxWQ (GF := GF) K tx r true q X ∗ ptr ↦ x ∗ wStkOwn r nl X.v rt ipg [x] }}
      (App (Val (ptr @!! go.GoType.PointerType elemRef.ty @!! go!"count")) (Val #()))
    {{ RET #(if x.node' = null then W64 1 else W64 0); wtxWQ K tx r true q X ∗ ptr ↦ x }} := by
  iintro %Φ ⟨Hw, He, #Hown⟩ HΦ
  by_cases hn : x.node' = null
  · have hvw : viewWF X.v := hc.1.2.2.2.2.2.2.2
    obtain ⟨pg, hpg, -, hpe, hinl⟩ := hlo x rt rfl rfl hn
    have hcnt : pageCount pg = 1 := by
      have hh := cnt X.v rt x e
      unfold leafCnt at hh
      rw [← hpe] at hh
      simpa [pgEnts, pageWs] using hh
    have h16 : 16 ≤ pg.length := by
      by_cases h0 : rt = 0
      · exact (hinl h0).2.2.2.1
      · unfold leafPgAt at hpg; rw [ite_eq_right h0] at hpg
        have := (Read.viewWF_page X.v hvw rt pg hpg).2.2.1
        omega
    ihave #Hsrc0 : ∃ src, ⌜src ≠ Src.stale⌝ ∗ srcLoc X.v x.page' src pg $$ []
    · by_cases h0 : rt = 0
      · subst rt
        simp [leafPgAt] at hpg
        subst pg
        iunfold wStkOwn at Hown
        icases Hown with ⟨-, #Hinl⟩
        iapply WKVs.wInlOwn_src X.v ipg x hn
        iexact Hinl
      · unfold leafPgAt at hpg; rw [ite_eq_right h0] at hpg
        rw [((hp.2.2.2 0 x rt rfl rfl).2.1 hn).2 h0]
        iexists Src.view
        isplitr
        · ipureintro; intro h; cases h
        · iapply srcLoc_view_page X.v rt pg hpg
    icases Hsrc0 with ⟨%src, -, #Hsrc⟩
    wp_apply WFirst.elemRef.count.wp_proofPage internal.common.Page.wp_Count K tx r true q X ptr x src pg
      hn h16 $$ [Hw He] as ⟨Hw, He⟩
    · iframe; iframe #
    rw [hcnt, ite_eq_left hn, show W64 (↑(1 : Nat) : Int) = W64 1 by rfl]
    iapply HΦ
    iframe
  · have hlo' : sLeafOK (CurB.bkt n).isRoot X.v ipg (wEs X (.bkt n)) [rt] ([] ++ [x]) := by
      intro y _ hy _ hy'
      simp at hy
      subst y; exact absurd hy' hn
    wp_apply WFirst.wp_top_count internal.common.Page.wp_Count K tx r true q X (.bkt n) bl rt
      ipg nl [] x [rt] ptr hc hp hlo' $$ [Hw He] as ⟨Hw, He, -⟩
    · iframe Hw He; simp only [List.nil_append]; iexact Hown
    rw [he, ite_eq_right hn, show leafCnt X.v [] [rt] ([] ++ [x]) = 0 by rfl,
      show W64 (↑(0 : Nat) : Int) = W64 0 by rfl]
    iapply HΦ
    iframe

/-- For a one-element stack, the upward scan never advances the only level. -/
private theorem Cursor.next.wp_proofSole (K : BC) (tx : Loc) (r : TxReg) (q : Qp) (X : WX)
    (n : GoString) (bl : Loc) (rt : Nat) (ipg : List w8) (nl : Loc → Option (Loc × Nat))
    (x : elemRef) (e : BoltEnt) (c : Loc) (stk : GoSlice) (hc : wCurCtx X (.bkt n) bl rt)
    (hp : sPathR nl X.v bl rt [x] [rt]) (hlo : sLeafOK false X.v ipg [e] [rt] [x])
    (he : wEs X (.bkt n) = []) (hi : 0 ≤ sint.Z x.index') :
    {{ wtxWQ (GF := GF) K tx r true q X ∗ c ↦ Cursor.mk bl stk ∗
        stk ↦* [x] ∗ wStkOwn r nl X.v rt ipg [x] }}
      (App (Val (c @!! go.GoType.PointerType Cursor.ty @!! go!"next")) (Val #()))
    {{ RET (PairV (PairV #slice.nil #slice.nil) #(W32 0)); wtxWQ K tx r true q X }} := by
  wp_start as ⟨Hw, Hc, Hs, #Hown⟩
  icases wtxWQ_pkgInit K tx r true q X $$ Hw with ⟨Hw, #Hpkg⟩
  ihave #Hcom : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
  · iPkgInit
  wp_auto
  ihave IH : ("Hw" ∷ wtxWQ K tx r true q X ∗ "Hcc" ∷ c ↦ Cursor.mk bl stk ∗
      "Hs" ∷ stk ↦* [x] : IProp GF) $$ [Hw Hc Hs]
  · simp only [named]; iframe
  wp_for IH
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  have hsl : sint.Z stk.len = 1 := by
    have h1 := Hsl.1; have h2 := Hsl.2
    rw [show sint.nat stk.len = (sint.Z stk.len).toNat from rfl, List.length_singleton] at h1
    omega
  ihave IH2 : (∃ (j : w64), "i" ∷ i_ptr ↦ j ∗ "Hs" ∷ stk ↦* [x] ∗
      "Hw" ∷ wtxWQ K tx r true q X ∗ "%Hj" ∷ ⌜j = W64 0 ∨ j = W64 (-1)⌝ : IProp GF) $$ [i Hs Hw]
  · iexists W64 0
    simp only [named]
    iframe Hs Hw
    isplitl
    · iExactEq i; congr 1; word
    · ipureintro; left; trivial
  wp_for IH2
  wp_if_destruct
  · have hj0 : j = W64 0 := by
      rcases Hj with h | h
      · exact h
      · rw [h] at Hif; simp at Hif
    subst j
    rw [ite_eq_left ⟨by decide, by rw [hsl]; decide⟩]
    icases ownSlice_elem_acc (sint.Z (W64 0)) x _ _ [x] (by decide) rfl $$ Hs with ⟨He, Hsback⟩
    wp_auto
    wp_apply countAfterDelete K tx r q X n bl rt ipg nl x e _ hc hp hlo he
      $$ [Hw He] as ⟨Hw, He⟩
    · iframe Hw He Hown
    have hno : ¬ sint.Z x.index' <
        sint.Z ((if x.node' = null then W64 1 else W64 0) - W64 1) := by
      split <;> word
    try wp_auto
    rw [decide_eq_false hno]
    wp_auto
    ihave Hs := Hsback $$ He
    rw [show [x].set (sint.Z (W64 0)).toNat x = [x] by rfl]
    wp_for_post
    iframe
    iexists W64 (-1)
    simp only [named]
    iframe Hs Hw
    isplitl
    · iExactEq i; congr 1
    · ipureintro; right; trivial
  · have hjm : j = W64 (-1) := by
      rcases Hj with h | h
      · rw [h] at Hif; simp at Hif
      · exact h
    subst j
    rw [decide_eq_true (by rfl)]
    wp_auto
    wp_for_post
    iapply HΦ
    iexact Hw

private theorem wp_unchanged (tx c : Loc) (γ : BoltName) (q : Qp) (T : TxView) (e : BoltEnt) :
    {{ boltTx (GF := GF) tx γ q T ∗ boltCur tx γ c T [e] (some 0) }}
      (App (Val (c @!! go.GoType.PointerType Cursor.ty @!! go!"Next")) (Val #()))
    {{ RET (PairV #slice.nil #slice.nil); boltTx tx γ q T }} := by
  iintro %Φ ⟨Ht, Hc⟩ HΦ
  wp_apply Cursor.wp_Next tx c γ q T [e] (some 0) $$ [$Ht $Hc] as %k %v ⟨Ht, -, Hkv⟩
  unfold curAt
  simp only [List.getElem?_cons_succ, List.getElem?_nil]
  icases Hkv with %h
  obtain ⟨rfl, rfl⟩ := h
  iapply HΦ
  iexact Ht

end Sole

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.bbolt.Assumptions]

/-- If the current bucket has one entry and the committed bucket has at most one,
the Next following deletion of that entry returns nil. Consume the old cursor
and retain the updated write transaction. -/
theorem Cursor.Next.wp_proofSole (tx c : Loc) (γ : BoltName) (q : Qp) (T : TxView)
    (n : GoString) (m : BktData) (e : BoltEnt) (hrw : T.rw = true)
    (hm : T.cur !! n = some m) (he : bktEnts m = [e])
    (hs : (bktEnts ((T.base !! n).getD ∅)).length ≤ 1) :
    {{ boltTx (GF := GF) tx γ q (T.setBkt n (m.delete e.1)) ∗
        boltCur tx γ c T [e] (some 0) }}
      (App (Val (c @!! go.GoType.PointerType Cursor.ty @!! go!"Next")) (Val #()))
    {{ RET (PairV #slice.nil #slice.nil); boltTx tx γ q (T.setBkt n (m.delete e.1)) }} := by
  iintro %Φ ⟨Ht, Hc⟩ HΦ
  have hfp : ∀ (r' : TxReg) (b : Loc) (n : GoString) (g : Nat),
      Persistent (handleFrag (GF := GF) r' b n g) := fun r' b n g => by
    unfold handleFrag; split <;> infer_instance
  have hnp : ∀ (r' : TxReg) (nl : Loc → Option (Loc × Nat)) (e : elemRef),
      Persistent (nodeLoc (GF := GF) r' nl e) := fun r' nl e => by
    unfold nodeLoc; split <;> infer_instance
  unfold boltCur boltCurDef
  icases Hc with (Hc | Hc)
  rotate_left
  · -- An update of an existing bucket leaves the root cursor unchanged.
    iapply Sole.wp_unchanged tx c γ q (T.setBkt n (m.delete e.1)) e $$ %Φ [Ht Hc] HΦ
    iframe Ht
    unfold boltCur boltCurDef
    iright
    unfold boltCurRootDef
    rw [Sole.root_entries T n m _ hm]
    iexact Hc
  unfold boltCurBktDef
  icases Hc with ⟨%r', %b, %a, %g, %stk, %els, %v', #Hreg', #Hh, Hc, Hs, Hcap, #Hvo', %Hes, Hbr⟩
  obtain ⟨hes, hg⟩ := Hes
  subst hg
  by_cases ha : n = a
  case neg =>
    -- The public cursor predicate also permits a different bucket with the same entries.
    iapply Sole.wp_unchanged tx c γ q (T.setBkt n (m.delete e.1)) e $$ %Φ [Ht Hc Hs Hcap Hbr] HΦ
    iframe Ht
    unfold boltCur boltCurDef
    ileft
    unfold boltCurBktDef
    iexists r', b, a, T.gen a, stk, els, v'
    simp only [TxView.setBkt, GMap.lookup_insert_eq_iff, ha, ↓reduceIte]
    iframe Hc Hs Hcap Hreg' Hvo' Hh
    isplitr
    · ipureintro; exact ⟨hes, trivial⟩
    iExactEq Hbr; rfl
  subst a
  unfold boltTx
  let U := T.setBkt n (m.delete e.1)
  have hurw : U.rw = true := hrw
  ihave Ht := (boltTxDef_wtxWQ _ _ tx q U hurw).1 $$ Ht
  icases Ht with ⟨%K, %r, %cv, %X, %HK, #Hfull, #Hvo, Hv, Hw, Hst, %Hf⟩
  obtain ⟨hok, hcur, hbase, hgens, hwr, hwc⟩ := Hf
  ihave #Hreg'' : reg (GF := GF) tx K.B r' $$ []
  · rw [HK.1]; iexact Hreg'
  icases wtxWQ_handle K tx r r' true q X b n (T.gen n) $$ [Hw] with ⟨Hw, %Hhd⟩
  · iframe; iframe #
  obtain ⟨hrr, hhd⟩ := Hhd
  subst hrr
  icases wtxWQ_reg_rw K tx r' true q X $$ Hw with ⟨Hw, -, %Hrw⟩
  ihave %Hvv := viewOf_agree r' X.v v' $$ [Hvo Hvo']
  · iframe #
  subst Hvv
  isimp only [Hrw, ↓reduceIte] at Hbr
  icases Hbr with ⟨%nl, %ipg, #Hnl, #Hinl, %Hpos⟩
  have hbl := gensOK_handle_bktLoc U X hgens b n hhd
  have hbr : b ≠ X.rl := by
    intro h
    unfold bktLoc at hbl
    cases hR : X.t.bs !! X.rl with
    | none => rw [hR] at hbl; cases hbl
    | some R =>
      rw [hR] at hbl
      simp only [Option.bind_some] at hbl
      exact hwr.2.2 R hR n b hbl h
  have hctx : wCurCtx X (.bkt n) b (wRoot X.v T n) :=
    ⟨hok, hbl, hwc.1, hwc.2.1 n b hbl, ⟨fun h => absurd h hbr, fun h => by cases h⟩⟩
  have hesX : wEs X (.bkt n) = [] := by
    rw [wEs_bkt, ← hcur]
    simp [U, TxView.setBkt, Sole.empty_entries m e he]
  obtain ⟨x, rfl, hp, hlo, hi⟩ := Sole.single nl X.v b _ ipg els e
    (sole_root T n hs X.v hok.2.2.2.2.2.2.2 hbase.symm) Hpos
  icases wtxWQ_pkgInit K tx r' true q X $$ Hw with ⟨Hw, #Hpkg⟩
  ihave #Hcom : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
  · iPkgInit
  icases wtxWQ_heapOK K tx r' true q X $$ Hw with ⟨Hw, %Hhok⟩
  icases wtxWQ_cur_tx_db K tx r' true q X (.bkt n) b _ hctx Hhok $$ Hw with
    ⟨%dq, Hbtx, Hdb, %Hdbn, Hwdb⟩
  wp_method_call; wp_call
  wp_auto
  rw [decide_eq_false Hdbn]
  simp only [Bool.not_false]
  wp_apply internal.common.wp_Assert
  try wp_auto
  ihave Hw := Hwdb $$ Hbtx Hdb
  wp_apply Sole.Cursor.next.wp_proofSole K tx r' q X n b _ ipg nl x e c stk hctx hp hlo hesX hi
    $$ [Hw Hc Hs] as Hw
  · iframe Hw Hc Hs; unfold wStkOwn; iframe Hnl Hinl
  try wp_auto
  try rw [decide_eq_true (show (W32 0 : w32) &&& W32 1 = W32 0 by decide)]
  try simp only [Bool.not_true]
  try wp_auto
  iapply HΦ
  iapply (boltTxDef_wtxWQ _ _ tx q U hurw).2
  iexists K, r', cv, X
  iframe Hfull Hvo Hv Hw Hst
  ipureintro
  exact ⟨HK, hok, hcur, hbase, hgens, hwr, hwc⟩

end Perennial.EtcdGrove.bbolt
