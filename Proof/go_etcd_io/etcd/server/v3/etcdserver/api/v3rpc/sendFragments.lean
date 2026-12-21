/-
Proof of `v3rpc.sendFragments.spec` (`Spec/.../v3rpc/sendFragments.lean`), over `proto.Size` of an owned
`*WatchResponse` (`proto.SizeWatchRespOwned`). Lean-first. The fast path sizes `wr` and sends it (W1,
`watchRespLit_send`); the loop sends fragments `cur`, fresh literals sharing `wr`'s header and event pointers,
each with at least one event (the inner loop cuts only when `len(cur.Events) > 1`), with the pure invariant
`fragsOk` (`WatchFrag.lean`). The sizes choose the cut only: nothing is assumed of them.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.sendFragments
public import Spec.google_golang_org.protobuf.proto.SizeWatchRespOwned

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

set_option hygiene false in
/-- The rest of an outer iteration of `sendFragments`, once the inner loop is done and `cur.Fragment`
set: `cur`'s fields (`cEvents ↦ es`, `csizeCache ↦ sc`, `Fragment ↦ fr`), `HesF : es ↦*□` its `j`
events, `hfr : fr = decide (k + j < m.evs.length)`, `hj1 : 1 ≤ j`, `hjk' : k + j ≤ ps.length`. Sends
`cur` and continues, breaks or returns. Shared by the two ways the inner loop ends. -/
local macro "frag_send" esT:term:max scT:term:max frT:term:max : tactic => `(tactic| (
    ihave Hlit : v3rpc.watchRespLit «$r0_ptr»
        (v3rpc.fragOf m ((m.evs.drop k).take j) (decide (k + j < m.evs.length))) $$
        [state Header WatchId Created Canceled CompactRevision CancelReason Fragment cEvents
         unknownFields csizeCache]
    · iunfold v3rpc.watchRespLit
      iexists ({ v with state' := zeroValDef, Fragment' := $frT, Events' := $esT, unknownFields' := slice.nil, sizeCache' := $scT } : etcdserverpb.WatchResponse)
      iexists hc, (ps.drop k).take j, DFrac.discard
      isplitl [state Header WatchId Created Canceled CompactRevision CancelReason Fragment cEvents
         unknownFields csizeCache]
      · iapply typedPointsto_combine _ _ _ Hcur0; simp only [TypedPointsto.typedPointstoDef]
        iframe
      simp only [v3rpc.fragOf]
      isplitr; · iexact Hh
      isplitr; · iexact HesF
      isplitr; · iapply v3rpc.evIs_zip_sub; iexact Hevs
      ipureintro
      exact ⟨trivial, hh, hhu, h1, h2, h3, h4, h5, hfr, by simp only [List.length_take, List.length_drop, hlen]⟩
    imod (v3rpc.watchRespLit_send _ _) $$ Hlit with #Hmsg
    ihave #Hm2 : v3rpc.watchRespMsg «$r0_ptr»
        (v3rpc.fragOf m ((m.evs.drop k).take j) (decide (k + j < m.evs.length))) $$ Hmsg
    iunfold v3rpc.watchRespMsg at Hm2
    icases Hm2 with ⟨-, %h', %sl', %qs', %hc', -, -, -, -, -, -, -, -, -, #cFrag, -⟩
    rw [show (v3rpc.fragOf m ((m.evs.drop k).take j) (decide (k + j < m.evs.length))).fragment =
      decide (k + j < m.evs.length) from rfl]
    try wp_auto
    wp_bind (App (Val #send) (Val #«$r0_ptr»))
    iapply Hsend $$ [HS Hmsg]
    · iframe HS Hmsg; ipureintro
      have := v3rpc.fragsOk_prefix m ms k (k + j) Hk.1 (by omega) (by omega)
      rwa [Nat.add_sub_cancel_left] at this
    iintro !> %err Herr
    wp_auto
    icases Herr with (⟨%He, HS⟩ | ⟨%He, HF⟩)
    · subst He
      wp_auto
      by_cases hlt : k + j < m.evs.length
      · simp only [decide_eq_true hlt]
        wp_auto
        wp_for_post
        iframe
        iexists (ms ++ [v3rpc.fragOf m ((m.evs.drop k).take j) true]), (k + j)
        rw [show ((k + j : Nat) : Int) = (k : Int) + (j : Int) by omega]
        iframe
        ipureintro
        have := v3rpc.fragsOk_step m ms k (k + j) Hk.1 (by omega) (by omega)
        rw [Nat.add_sub_cancel_left] at this
        exact ⟨this, hlt⟩
      · simp only [decide_eq_false hlt]
        wp_auto
        wp_for_post
        iapply HΦ
        ileft
        isplitr; · ipureintro; rfl
        iexists _; iframe HS
        ipureintro
        have hj : j = m.evs.length - k := by omega
        have := v3rpc.fragsOk_last m ms k Hk.1 Hk.2
        rw [← hj] at this
        exact this
    · cases err with
      | nil => exact absurd rfl He
      | ok e =>
        wp_auto
        wp_for_post
        iapply HΦ
        iright; iframe HF; ipureintro; exact He
    ))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.sendFragments.wp_proof
    (wp_Size : proto.SizeWatchRespOwned.spec (GF := GF) (hG := hG)) :
    v3rpc.sendFragments.spec (GF := GF) (hG := hG) := by
  intro wr m mrb send S F
  wp_start as ⟨Hlit, HS, #Hsend⟩
  iunfold v3rpc.watchRespLit at Hlit
  icases Hlit with ⟨%v, %hc, %ps, %ds, Hwr, #Hh, Hps, #Hevs, %Hp⟩
  obtain ⟨hu, hh, hhu, h1, h2, h3, h4, h5, h6, hlen⟩ := Hp
  ihave #Hroc := v3rpc.evIs_zip_eventRoC ps m.evs hlen $$ Hevs
  ihave %Hwr0 := typedPointsto_not_null _ _ _ $$ Hwr
  wp_auto
  ipersist sendFunc
  ipersist maxRequestBytes
  ipersist wr
  ihave #Hproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave Hu0 := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hown : EtcdPb.watchRespOwnV wr v (v3rpc.watchRespCOfLit m hc) ps $$ [Hwr Hps Hu0]
  · iunfold EtcdPb.watchRespOwnV
    simp only [v3rpc.watchRespCOfLit, EtcdPb.optHdr]
    iframe Hwr
    isplitr
    · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, ufWire_nil _⟩
    isplitr
    · iexact Hh
    isplitl [Hps]
    · iexists ds; iexact Hps
    isplitr
    · iexact Hroc
    iexists (DFrac.own 1); rw [hu]; iexact Hu0
  wp_apply (wp_Size wr v _ ps) $$ [$Hproto $Hown] as %n ⟨%sc', Hown⟩
  iunfold EtcdPb.watchRespOwnV at Hown
  icases Hown with ⟨Hwr, -, -, ⟨%ds2, Hps⟩, -, ⟨%du, Hu⟩⟩
  ihave %Hpsl := ownSlice_len _ _ _ $$ Hps
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hps
  simp only at Hpsl Hwf
  iStructNamed Hwr
  irename : ("_" ∷ True : IProp GF) => Htriv
  iclear Htriv
  by_cases hsz : uint.Z n < uint.Z mrb
  · simp only [decide_eq_true hsz]
    wp_auto
    ihave Hwr : wr ↦ ({ v with sizeCache' := sc' } : etcdserverpb.WatchResponse) $$
        [state Header WatchId Created Canceled CompactRevision CancelReason Fragment Events unknownFields sizeCache]
    · iapply typedPointsto_combine _ _ _ Hwr0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave Hlit : v3rpc.watchRespLit wr m $$ [Hwr Hps]
    · iunfold v3rpc.watchRespLit
      iexists { v with sizeCache' := sc' }, hc, ps, ds2
      iframe Hwr Hh Hps Hevs
      ipureintro; exact ⟨hu, hh, hhu, h1, h2, h3, h4, h5, h6, hlen⟩
    imod (v3rpc.watchRespLit_send wr m) $$ Hlit with #Hmsg
    try wp_auto
    wp_bind (App (Val #send) (Val #wr))
    iapply Hsend $$ [HS Hmsg]
    · iframe HS Hmsg; ipureintro; exact v3rpc.fragPrefix_whole m
    iintro !> %err Herr
    wp_auto
    iapply HΦ
    icases Herr with (⟨%He, HS⟩ | ⟨%He, HF⟩)
    · simp only [List.nil_append]
      ileft; isplitr
      · ipureintro; exact He
      iexists [m]; iframe HS; ipureintro; exact v3rpc.fragmentsOf_whole m
    · iright; iframe HF; ipureintro; exact He
  · simp only [decide_eq_false hsz]
    wp_auto
    by_cases hl2 : sint.Z v.Events'.len < sint.Z (W64 2)
    · simp only [decide_eq_true hl2]
      wp_auto
      ihave Hwr : wr ↦ ({ v with sizeCache' := sc' } : etcdserverpb.WatchResponse) $$
          [state Header WatchId Created Canceled CompactRevision CancelReason Fragment Events unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hwr0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ihave Hlit : v3rpc.watchRespLit wr m $$ [Hwr Hps]
      · iunfold v3rpc.watchRespLit
        iexists { v with sizeCache' := sc' }, hc, ps, ds2
        iframe Hwr Hh Hps Hevs
        ipureintro; exact ⟨hu, hh, hhu, h1, h2, h3, h4, h5, h6, hlen⟩
      imod (v3rpc.watchRespLit_send wr m) $$ Hlit with #Hmsg
      try wp_auto
      wp_bind (App (Val #send) (Val #wr))
      iapply Hsend $$ [HS Hmsg]
      · iframe HS Hmsg; ipureintro; exact v3rpc.fragPrefix_whole m
      iintro !> %err Herr
      wp_auto
      iapply HΦ
      icases Herr with (⟨%He, HS⟩ | ⟨%He, HF⟩)
      · simp only [List.nil_append]
        ileft; isplitr
        · ipureintro; exact He
        iexists [m]; iframe HS; ipureintro; exact v3rpc.fragmentsOf_whole m
      · iright; iframe HF; ipureintro; exact He
    simp only [decide_eq_false hl2]
    wp_auto
    have hn2 : 2 ≤ m.evs.length := by rw [← hlen, Hpsl.1]; word
    ipersist Header; ipersist WatchId; ipersist Created; ipersist Canceled; ipersist CompactRevision
    ipersist CancelReason; ipersist Events; ipersist Hps
    iclear Hu state Fragment unknownFields sizeCache
    irename Header => wHeader
    irename WatchId => wWatchId
    irename Created => wCreated
    irename Canceled => wCanceled
    irename CompactRevision => wCompactRevision
    irename CancelReason => wCancelReason
    irename Events => wEvents
    ihave Hinv : iprop(∃ (ms : List WatchRespM) (k : Nat),
        "idx" ∷ idx_ptr ↦ W64 k ∗ "HS" ∷ S ms ∗ "Hres" ∷ «$res0_ptr» ↦ GoInterface.nil ∗
        "%Hk" ∷ ⌜v3rpc.fragsOk m ms k ∧ k < m.evs.length⌝) $$ [idx HS «$res0»]
    · iexists [], 0
      iframe
      ipureintro; exact ⟨v3rpc.fragsOk_nil m, by omega⟩
    wp_for Hinv
    try wp_auto
    wp_apply (wp_slice_make2 (V := Loc) (W64 0)) as %sl0 ⟨Hsl0, Hcap0⟩
    · ipureintro; word
    try wp_auto
    ihave %Hcur0 := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamed «$r0»
    irename : ("_" ∷ True : IProp GF) => Htriv
    iclear Htriv
    have hkl : k < ps.length := by rw [hlen]; exact Hk.2
    rw [ite_eq_left (by refine ⟨by word, by word, Hwf.2⟩)]
    wp_auto
    ihave #Hrange := (ownSlice_slice (W64 k) v.Events'.len v.Events' DFrac.discard ps
      ⟨by word, by word, Int.le_refl _⟩).1 $$ Hps
    icases Hrange with ⟨-, Hrange, -⟩
    have hsub : subslice (sint.nat (W64 (k : Int))) (sint.nat v.Events'.len) ps = ps.drop k := by
      unfold subslice
      rw [List.take_of_length_le (by rw [Hpsl.1]; exact Nat.le_refl _)]
      congr 1; word
    rw [hsub]
    ipersist cur
    imod ownSlice_persist _ _ _ $$ Hsl0 with Hsl0
    ihave HJ : iprop(∃ (j : Nat) (es : GoSlice) (sc : w32) (evv : Loc),
        "i" ∷ i_ptr ↦ W64 j ∗ "idx" ∷ idx_ptr ↦ W64 (k + j) ∗ "ev" ∷ ev_ptr ↦ evv ∗
        "cEvents" ∷ «$r0_ptr».[etcdserverpb.WatchResponse, go!"Events"] ↦ es ∗
        "csizeCache" ∷ «$r0_ptr».[etcdserverpb.WatchResponse, go!"sizeCache"] ↦ sc ∗
        "Hes" ∷ es ↦*□ (ps.drop k).take j ∗ "Hcap" ∷ ownSliceCap Loc es (DFrac.own 1) ∗
        "%Hj" ∷ ⌜k + j ≤ ps.length⌝) $$ [i idx ev Events sizeCache Hsl0 Hcap0]
    · iexists 0, sl0, _, _
      simp only [List.take_zero, List.replicate]
      rw [show ((k : Int) + ((0 : Nat) : Int)) = k by omega]
      iframe i idx ev Events sizeCache Hcap0
      isplitl [Hsl0]
      · iexact Hsl0
      ipureintro; omega
    wp_for HJ
    have hlenk : sint.Z (v.Events'.len - W64 (k : Int)) = (ps.length - k : Nat) := by
      rw [Hpsl.1]; word
    by_cases hjc : j < ps.length - k
    · simp only [show sint.Z (W64 (j : Int)) < sint.Z (v.Events'.len - W64 (k : Int)) by
        rw [hlenk]; word, decide_true, ↓reduceIte]
      wp_auto
      obtain ⟨pe, hpe⟩ : ∃ pe, (ps.drop k)[j]? = some pe :=
        ⟨_, List.getElem?_eq_getElem (by rw [List.length_drop]; omega)⟩
      rw [ite_eq_left (by refine ⟨by word, by rw [hlenk]; word⟩)]
      wp_apply (wp_load_slice_index _ (sint.Z (W64 (j : Int))) (ps.drop k) DFrac.discard pe (by word))
        $$ [$Hrange] as -
      · ipureintro; rw [show (sint.Z (W64 (j : Int))).toNat = j by word]; exact hpe
      try wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      simp only [go.arrayLiteralSize, List.foldl]
      try wp_auto
      wp_apply wp_slice_append_dfrac es _ DFrac.discard _ [pe] (DFrac.own 1) $$ [$Hes $Hcap $Hsl1]
        as %es' ⟨#Hes', Hcap, -⟩
      · ipureintro; exact DFrac.valid_discard
      try wp_auto
      have htk : (ps.drop k).take j ++ [pe] = (ps.drop k).take (j + 1) := by
        rw [List.take_add_one, hpe]; rfl
      ihave #Hes2 : (es' ↦*□ (ps.drop k).take (j + 1) : IProp GF) $$ []
      · rw [← htk]; iexact Hes'
      iclear Hes'
      ihave %Hesl := ownSlice_len _ _ _ $$ Hes2
      simp only [List.length_take, List.length_drop] at Hesl
      have hstep : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
      have hstepk : W64 ((k : Int) + (j : Int)) + W64 1 = W64 ((k : Int) + ((j + 1 : Nat) : Int)) := by
        word
      by_cases hj0 : j = 0
      · simp only [show ¬ sint.Z (W64 1) < sint.Z es'.len by rw [hj0] at Hesl; word, decide_false]
        wp_auto
        wp_for_post
        rw [hstep, hstepk]
        iframe
        iexists (j + 1), es', _, _
        iframe
        isplitr; · iexact Hes2
        ipureintro; omega
      · simp only [show sint.Z (W64 1) < sint.Z es'.len by word, decide_true]
        wp_auto
        obtain ⟨cv, hcv⟩ : ∃ cv : etcdserverpb.WatchResponse,
            cv = ({ v with state' := zeroValDef, Fragment' := true, Events' := es', unknownFields' := slice.nil, sizeCache' := sc } : etcdserverpb.WatchResponse) :=
          ⟨_, rfl⟩
        ihave Hcur : «$r0_ptr» ↦ cv $$ [state Header WatchId Created Canceled CompactRevision
            CancelReason Fragment cEvents unknownFields csizeCache]
        · rw [hcv]; iapply typedPointsto_combine _ _ _ Hcur0
          simp only [TypedPointsto.typedPointstoDef]; iframe
        have hlj : ((ps.drop k).take (j + 1)).length = ((m.evs.drop k).take (j + 1)).length := by
          simp only [List.length_take, List.length_drop, hlen]
        ihave #Hsub := v3rpc.evIs_zip_eventRoC _ _ hlj $$ [] 
        · iapply v3rpc.evIs_zip_sub; iexact Hevs
        ihave Hown : EtcdPb.watchRespOwnV «$r0_ptr» _
            (v3rpc.watchRespCOfLit (v3rpc.fragOf m ((m.evs.drop k).take (j + 1)) true) hc)
            ((ps.drop k).take (j + 1)) $$ [Hcur]
        · iunfold EtcdPb.watchRespOwnV
          simp only [v3rpc.watchRespCOfLit, v3rpc.fragOf, EtcdPb.optHdr]
          iframe Hcur
          rw [hcv]; simp only
          isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, trivial, ufWire_nil _⟩
          isplitr; · iexact Hh
          isplitr; · iexists DFrac.discard; iexact Hes2
          isplitr; · iexact Hsub
          iexists (DFrac.own 1); iexact Hu0
        wp_apply (wp_Size «$r0_ptr» _ _ _) $$ [$Hproto $Hown] as %n2 ⟨%sc2, Hown⟩
        iunfold EtcdPb.watchRespOwnV at Hown
        icases Hown with ⟨Hcur, -, -, -, -, -⟩
        iStructNamed Hcur
        irename : ("_" ∷ True : IProp GF) => Htriv
        iclear Htriv
        irename Events => cEvents
        irename sizeCache => csizeCache
        subst hcv
        simp only
        by_cases hge : uint.Z mrb ≤ uint.Z n2
        · simp only [decide_eq_true hge]
          wp_auto
          have hcap := Hesl
          ihave %Hwf2 := ownSlice_wf _ _ _ $$ Hes2
          rw [ite_eq_left (by refine ⟨by word, by word, by word⟩)]
          wp_auto
          ihave #Hbr := (ownSlice_slice (W64 0) (es'.len - W64 1) es' DFrac.discard _
            ⟨by word, by word, by word⟩).1 $$ Hes2
          icases Hbr with ⟨-, Hbr, -⟩
          have hsub2 : subslice (sint.nat (W64 0)) (sint.nat (es'.len - W64 1)) ((ps.drop k).take (j + 1))
              = (ps.drop k).take j := by
            unfold subslice
            rw [show sint.nat (es'.len - W64 1) = j by word, show sint.nat (W64 0) = 0 by word,
              List.drop_zero, List.take_take, Nat.min_eq_left (Nat.le_succ j)]
          rw [hsub2]
          wp_for_post
          have hj1 : 1 ≤ j := by omega
          have hjk : k + j < ps.length := by omega
          have hne : W64 ((k : Int) + (j : Int)) ≠ v.Events'.len := by
            intro h; have := congrArg sint.Z h; word
          simp only [decide_eq_false hne]
          try wp_auto
          have hfr : true = decide (k + j < m.evs.length) := by rw [← hlen]; simp [hjk]
          irename Hbr => HesF
          frag_send (slice.slice es' Loc (W64 0) (es'.len - W64 1)) sc2 true
        · simp only [decide_eq_false hge]
          wp_auto
          wp_for_post
          rw [hstep, hstepk]
          iframe
          iexists (j + 1), es', _, _
          iframe
          isplitr; · iexact Hes2
          ipureintro; omega
    · simp only [show ¬ sint.Z (W64 (j : Int)) < sint.Z (v.Events'.len - W64 (k : Int)) by
        rw [hlenk]; word, decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      have hj1 : 1 ≤ j := by omega
      have hjend : k + j = ps.length := by omega
      have heq : W64 ((k : Int) + (j : Int)) = v.Events'.len := by
        have := Hpsl.1; word
      simp only [decide_eq_true heq]
      wp_auto
      have hfr : false = decide (k + j < m.evs.length) := by rw [← hlen]; simp [hjend]
      ipersist Hes
      irename Hes => HesF
      frag_send es sc false

end proof

end EtcdGrove
end Perennial
