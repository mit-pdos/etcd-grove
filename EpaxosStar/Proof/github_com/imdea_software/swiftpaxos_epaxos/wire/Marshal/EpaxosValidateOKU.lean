/-
`epaxos.ValidateOK`'s `Unmarshal` (internal to the wire package; EPaxos*'s, the part's own): the 16-byte
header, then the three `[]int32` slices, each read by a loop that sets `bs = b[:4]` (`Epaxos/`'s
`PreAcceptReply` proof's first slice loop, three times). Generated once by a script (its text is
regular); edit it as any proof.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.Marshal.EpaxosDecode
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.Marshal.EpaxosFixed

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode github_com.imdea_software.swiftpaxos_epaxos.kvs wmsg

attribute [local instance] GooseGlobalGS.gooseInvGS

theorem msg_validateOK (m : Msg) (h : m.kind = some MsgKind.validateOK ∧ m.wf) :
    ∃ p, m = .validateOK p ∧ (depsWf p.iReplica ∧ depsWf p.iInstance ∧ depsWf p.iStatus) := by
  obtain ⟨hk, hw⟩ := h
  cases m <;> simp [Msg.kind] at hk
  exact ⟨_, rfl, hw⟩

/-- After all the expected `int32`s of a slice, the stream is the rest. -/
theorem vok_deps_done (ds rdd : List w32) (hl : rdd.length = ds.length) (t rest : List w8)
    (h : (rdd.map u32Le).flatten ++ t <+: (ds.map u32Le).flatten ++ rest) : t <+: rest := by
  obtain ⟨u, hu⟩ := h
  rw [List.append_assoc] at hu
  exact ⟨u, (flatten_map_prefix (fun _ => True) u32Le (fun a b _ _ => u32Le_prefix a b) rdd ds
    (by simp) (by simp) hl _ _ hu).2⟩

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [epaxos.Assumptions] [bufio.Assumptions] [io.Assumptions]
variable [EpBufioDeps GF]

set_option goose.wp.extras true

theorem epaxos.Unmarshal.spec_validateOK : epaxos.Unmarshal.spec (GF := GF) MsgKind.validateOK := by
  dsimp only [epaxos.Unmarshal.spec, MsgKind.ty]
  intro l br rd R
  wp_start as ⟨Hown, #Hnext, Hl⟩
  iunfold ownAny at Hl
  icases Hl with ⟨%v0, Hl⟩
  ihave ⟨Hl, %Hnn⟩ := typedPointsto_not_null_dup $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨AcceptorId, Replica, Instance, Ballot, IReplica, IInstance, IStatus, -⟩
  have hts : go.typeSetContains (go.GoType.PointerType bufio.Reader.ty) epaxos.byteReader.ty = true := by
    go_type_set
  wp_auto
  rw [hts]
  simp only [↓reduceIte]
  wp_auto
  ihave Hb := zero_array b_ptr (W64 16) 16 rfl 16 rfl $$ b
  ihave ⟨Hbs, Hback⟩ := array_slice_acc b_ptr _ (W64 16) (W64 16) 16 rfl
    (by simp only [List.length_replicate]; rfl) (by simp) (by simp) $$ Hb
  wp_apply wp_ReadAtLeast_br br rd R _ _ (W64 16) (by simp; decide) $$ [$Hpkg2 $Hown $Hbs]
    as %n %err ⟨%d, %Hd, Hbs, Hown⟩
  obtain ⟨-, hdl, hiff⟩ := Hd
  rcases err with ei | _
  · -- an error
    wp_auto
    iapply HΦ
    iright
    isplitr
    · ipureintro; simp
    iexists d
    iframe Hown
    iunfold ownAny
    iexists v0
    iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe AcceptorId Replica Instance Ballot IReplica IInstance IStatus
  have hd16 : d.length = 16 := by
    have := hiff.mp rfl
    have h16 : sint.Z (W64 16) = 16 := rfl
    simp only [List.length_take, List.length_replicate] at hdl; omega
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, rfl⟩ :=
    list16 d hd16
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.take_replicate,
    List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil, Nat.min_self]
  wp_auto
  wload; wload; wload; wload; wload; wload; wload; wload
  wload; wload; wload; wload; wload; wload; wload; wload
  rw [← encoding.binary.leToU32_4 w0, ← encoding.binary.leToU32_4 w4,
    ← encoding.binary.leToU32_4 w8', ← encoding.binary.leToU32_4 w12]
  ihave Hb := Hback $$ %_ %(by simp) Hbs
  ihave Harr := arrBytes_intro b_ptr (W64 16) _ (by simp; rfl) $$ Hb
  have hrv := epaxos.readVarint.wp_proofHolds (GF := GF)
  unfold epaxos.readVarint.spec at hrv
  -- the slice `iReplica`
  have hpre0 : ∀ (p : wmsg.ValidateOK) (t ext : List w8), (depsWf p.iReplica ∧ depsWf p.iInstance ∧ depsWf p.iStatus) →
      [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (t) <+: Msg.body (.validateOK p) ++ ext →
      t <+: encLen p.iReplica.length ++ ((p.iReplica.map u32Le).flatten ++ (encLen p.iInstance.length ++ ((p.iInstance.map u32Le).flatten ++ (encLen p.iStatus.length ++ ((p.iStatus.map u32Le).flatten ++ (ext)))))) := by
    intro p t ext _ hp
    simp only [Msg.body, encValidateOK, encDeps] at hp
    exact pfx_skip (P := [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15])
      (P' := u32Le p.acceptorId ++ u32Le p.replica ++ u32Le p.inst ++ u32Le p.ballot)
      (by simp [u32Le_length])
      (by simpa only [List.append_assoc, List.cons_append, List.singleton_append] using hp)
  ihave #Hn0 := nextIs_shift rd R ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15])
    Msg.body _ varintEnc (fun _ => True) (fun m ext t hwf hp => by
      obtain ⟨p, rfl, hw⟩ := msg_validateOK m hwf
      exact varint_next _ (by have := hw.1; unfold depsWf at this; omega) _ _
        (hpre0 p t ext hw (by simpa only [List.append_assoc] using hp))) $$ Hnext
  try simp only [List.append_assoc] at *
  wp_apply hrv br rd _ $$ [$Hpkg $Hpkg2 $Hown $Hn0] as %x0 %err0 H0
  icases H0 with (⟨%he0, Hown⟩ | ⟨%he0, %d0, Hown⟩)
  rotate_left
  · -- an error
    rcases err0 with ei | _
    · wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; simp
      iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (d0))
      simp only [List.append_assoc]
      iframe Hown
      iunfold ownAny
      iexists epaxos.ValidateOK.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7]) (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) v0.IReplica' v0.IInstance' v0.IStatus'
      iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe AcceptorId Replica Instance Ballot IReplica IInstance IStatus
    · exact absurd rfl he0
  subst he0
  try simp only [List.append_assoc] at *
  ihave ⟨Hown, Hp0⟩ := nextIs_read br rd R _ Msg.body _ $$ [$Hnext $Hown]
  imod Hp0 with %Hp0
  obtain ⟨n0, hn0, hx0⟩ : ∃ n0 : Nat, n0 < 2 ^ 62 ∧ x0 = W64 (n0 : Int) := by
    obtain ⟨m, ext, hwf, hp⟩ := Hp0
    obtain ⟨p, rfl, hw⟩ := msg_validateOK m hwf
    have h2 := hpre0 p (varintEnc x0) ext hw (by simpa only [List.append_assoc] using hp)
    exact ⟨_, hw.1, (varint_head x0 _ (by have := hw.1; unfold depsWf at this; omega) [] _
      (by simpa only [List.append_assoc, List.append_nil] using h2)).1⟩
  subst hx0
  have hn0Z : sint.Z (W64 (n0 : Int)) = n0 := sint_Z_W64_length (by omega)
  wp_auto
  wp_apply (wp_slice_make2 (V := w32)) as %rs ⟨Hrs, -⟩
  · ipureintro; omega
  (try wp_auto)
  have hsn0 : sint.nat (W64 (n0 : Int)) = n0 := by
    show (sint.Z (W64 (n0 : Int))).toNat = n0; rw [hn0Z]; simp
  rw [hsn0]
  have hafter0 : ∀ (p : wmsg.ValidateOK) (u ext : List w8), (depsWf p.iReplica ∧ depsWf p.iInstance ∧ depsWf p.iStatus) →
      [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ u) <+: Msg.body (.validateOK p) ++ ext →
      n0 = p.iReplica.length ∧ u <+: (p.iReplica.map u32Le).flatten ++ (encLen p.iInstance.length ++ ((p.iInstance.map u32Le).flatten ++ (encLen p.iStatus.length ++ ((p.iStatus.map u32Le).flatten ++ (ext))))) := by
    intro p u ext hw hp
    have h1 := hpre0 p _ ext hw hp
    obtain ⟨h2, h3⟩ := varint_head _ p.iReplica.length (by have := hw.1; unfold depsWf at this; omega) _ _
      (by simpa only [List.append_assoc] using h1)
    exact ⟨W64_nat_inj n0 p.iReplica.length (by omega) (by have := hw.1; unfold depsWf at this; omega) h2,
      by simpa only [List.append_assoc] using h3⟩
  ihave HL0 : (∃ (j : Nat) (r0 : List w32) (sv : GoSlice),
      "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "Hown" ∷ rdOwn br rd (R ++ ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten)))) ∗
      "Hrs" ∷ rs ↦* (r0 ++ List.replicate (n0 - j) (zero_val w32)) ∗
      "bs" ∷ bs_ptr ↦ sv ∗
      "Harr" ∷ arrBytes b_ptr (W64 16) ∗
      "%Hinv0" ∷ ⌜r0.length = j ∧ j ≤ n0⌝ : IProp GF)
    $$ [i Hown Hrs bs Harr]
  · iexists 0, [], _
    simp only [List.map_nil, List.flatten_nil, List.append_nil, Nat.sub_zero, List.nil_append,
      List.length_nil, List.append_assoc]
    iframe
    ipureintro; simp
  wp_for HL0
  obtain ⟨hrl0, hj0⟩ := Hinv0
  have hjZ : sint.Z (W64 (j : Int)) = j := sint_Z_W64_length (by omega)
  by_cases hlt : j < n0
  · rw [decide_eq_true (show sint.Z (W64 (j : Int)) < sint.Z (W64 (n0 : Int)) by omega)]
    simp only [ite_true]
    wp_auto
    ihave ⟨%L4, %hL4, Hbs, Hback2⟩ := arrBytes_slice b_ptr (W64 4) (W64 16) 4 rfl (by decide)
      (by decide) $$ Harr
    wp_apply wp_ReadAtLeast_br br rd _ _ _ (W64 4) (by rw [hL4]; exact Int.le_refl _)
      $$ [$Hpkg2 $Hown $Hbs] as %n5 %err5 ⟨%y4, %Hd5, Hbs, Hown⟩
    obtain ⟨-, hdl5, hiff5⟩ := Hd5
    rcases err5 with ei | _
    · -- an error
      wp_auto
      wp_for_post
      iapply HΦ
      iright
      isplitr
      · ipureintro; simp
      iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (y4))))
      simp only [List.append_assoc]
      iframe Hown
      iunfold ownAny
      iexists epaxos.ValidateOK.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7]) (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) rs v0.IInstance' v0.IStatus'
      iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe AcceptorId Replica Instance Ballot IReplica IInstance IStatus
    have hy4 : y4.length = 4 := by
      have := hiff5.mp rfl
      have h4 : sint.Z (W64 4) = 4 := rfl
      omega
    obtain ⟨z0, z1, z2, z3, rfl⟩ := list4 y4 hy4
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
    wp_auto
    wload; wload; wload; wload
    ihave Harr := Hback2 $$ %_ %(by rfl) Hbs
    ihave %hrsl := ownSlice_len _ _ _ $$ Hrs
    have hrsZ : sint.Z rs.len = n0 := by
      have := slice_len_int _ _ hrsl
      simp only [List.length_append, List.length_replicate] at this
      omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), hjZ,
      ← encoding.binary.leToU32_4 z0]
    wp_apply wp_store_slice_index rs (j : Int) _ (leToU32 [z0, z1, z2, z3]) $$ [Hrs] as Hrs
    · iframe Hrs; ipureintro; simp; omega
    have hset : (r0 ++ List.replicate (n0 - j) (zero_val w32)).set (j : Int).toNat
        (leToU32 [z0, z1, z2, z3]) = (r0 ++ [leToU32 [z0, z1, z2, z3]]) ++
          List.replicate (n0 - (j + 1)) (zero_val w32) := by
      rw [Int.toNat_natCast, ← hrl0, List.set_append_right _ _ (by omega), Nat.sub_self,
        show n0 - r0.length = (n0 - (r0.length + 1)) + 1 by omega, List.replicate_succ,
        List.set_cons_zero]
      simp
    rw [hset]
    wp_for_post
    rw [w64_succ]
    iframe
    iexists j + 1, r0 ++ [leToU32 [z0, z1, z2, z3]], _
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
      leToU32_le [z0, z1, z2, z3] rfl] at *
    iframe
    ipureintro
    refine ⟨by simp; omega, by omega⟩
  · rw [decide_eq_false (show ¬ sint.Z (W64 (j : Int)) < sint.Z (W64 (n0 : Int)) by omega)]
    have hjd' : n0 = j := by omega
    subst hjd'
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Nat.sub_self, List.replicate_zero, List.append_nil]
    wp_auto
    -- the slice `iInstance`
    have hpre1 : ∀ (p : wmsg.ValidateOK) (t ext : List w8), (depsWf p.iReplica ∧ depsWf p.iInstance ∧ depsWf p.iStatus) →
        [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (t))) <+: Msg.body (.validateOK p) ++ ext →
        t <+: encLen p.iInstance.length ++ ((p.iInstance.map u32Le).flatten ++ (encLen p.iStatus.length ++ ((p.iStatus.map u32Le).flatten ++ (ext)))) := by
      intro p t ext hw hp
      obtain ⟨hn', hu⟩ := hafter0 p _ ext hw (by simpa only [List.append_assoc] using hp)
      exact vok_deps_done p.iReplica r0 (by omega) _ _ hu
    ihave #Hn1 := nextIs_shift rd R ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten)))
      Msg.body _ varintEnc (fun _ => True) (fun m ext t hwf hp => by
        obtain ⟨p, rfl, hw⟩ := msg_validateOK m hwf
        exact varint_next _ (by have := hw.2.1; unfold depsWf at this; omega) _ _
          (hpre1 p t ext hw (by simpa only [List.append_assoc] using hp))) $$ Hnext
    try simp only [List.append_assoc] at *
    wp_apply hrv br rd _ $$ [$Hpkg $Hpkg2 $Hown $Hn1] as %x1 %err1 H1
    icases H1 with (⟨%he1, Hown⟩ | ⟨%he1, %d1, Hown⟩)
    rotate_left
    · -- an error
      rcases err1 with ei | _
      · wp_auto
        iapply HΦ
        iright
        isplitr
        · ipureintro; simp
        iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (d1))))
        simp only [List.append_assoc]
        iframe Hown
        iunfold ownAny
        iexists epaxos.ValidateOK.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7]) (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) rs v0.IInstance' v0.IStatus'
        iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe AcceptorId Replica Instance Ballot IReplica IInstance IStatus
      · exact absurd rfl he1
    subst he1
    try simp only [List.append_assoc] at *
    ihave ⟨Hown, Hp1⟩ := nextIs_read br rd R _ Msg.body _ $$ [$Hnext $Hown]
    imod Hp1 with %Hp1
    obtain ⟨n1, hn1, hx1⟩ : ∃ n1 : Nat, n1 < 2 ^ 62 ∧ x1 = W64 (n1 : Int) := by
      obtain ⟨m, ext, hwf, hp⟩ := Hp1
      obtain ⟨p, rfl, hw⟩ := msg_validateOK m hwf
      have h2 := hpre1 p (varintEnc x1) ext hw (by simpa only [List.append_assoc] using hp)
      exact ⟨_, hw.2.1, (varint_head x1 _ (by have := hw.2.1; unfold depsWf at this; omega) [] _
        (by simpa only [List.append_assoc, List.append_nil] using h2)).1⟩
    subst hx1
    have hn1Z : sint.Z (W64 (n1 : Int)) = n1 := sint_Z_W64_length (by omega)
    wp_auto
    wp_apply (wp_slice_make2 (V := w32)) as %is ⟨His, -⟩
    · ipureintro; omega
    (try wp_auto)
    have hsn1 : sint.nat (W64 (n1 : Int)) = n1 := by
      show (sint.Z (W64 (n1 : Int))).toNat = n1; rw [hn1Z]; simp
    rw [hsn1]
    have hafter1 : ∀ (p : wmsg.ValidateOK) (u ext : List w8), (depsWf p.iReplica ∧ depsWf p.iInstance ∧ depsWf p.iStatus) →
        [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (varintEnc (W64 (n1 : Int)) ++ u))) <+: Msg.body (.validateOK p) ++ ext →
        n1 = p.iInstance.length ∧ u <+: (p.iInstance.map u32Le).flatten ++ (encLen p.iStatus.length ++ ((p.iStatus.map u32Le).flatten ++ (ext))) := by
      intro p u ext hw hp
      have h1 := hpre1 p _ ext hw hp
      obtain ⟨h2, h3⟩ := varint_head _ p.iInstance.length (by have := hw.2.1; unfold depsWf at this; omega) _ _
        (by simpa only [List.append_assoc] using h1)
      exact ⟨W64_nat_inj n1 p.iInstance.length (by omega) (by have := hw.2.1; unfold depsWf at this; omega) h2,
        by simpa only [List.append_assoc] using h3⟩
    ihave HL1 : (∃ (j : Nat) (r1 : List w32) (sv : GoSlice),
        "i" ∷ i_ptr ↦ W64 (j : Int) ∗
        "Hown" ∷ rdOwn br rd (R ++ ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (varintEnc (W64 (n1 : Int)) ++ ((r1.map u32Le).flatten)))))) ∗
        "His" ∷ is ↦* (r1 ++ List.replicate (n1 - j) (zero_val w32)) ∗
        "bs" ∷ bs_ptr ↦ sv ∗
        "Harr" ∷ arrBytes b_ptr (W64 16) ∗
        "%Hinv1" ∷ ⌜r1.length = j ∧ j ≤ n1⌝ : IProp GF)
      $$ [i Hown His bs Harr]
    · iexists 0, [], _
      simp only [List.map_nil, List.flatten_nil, List.append_nil, Nat.sub_zero, List.nil_append,
        List.length_nil, List.append_assoc]
      iframe
      ipureintro; simp
    wp_for HL1
    obtain ⟨hrl1, hj1⟩ := Hinv1
    have hjZ : sint.Z (W64 (j : Int)) = j := sint_Z_W64_length (by omega)
    by_cases hlt : j < n1
    · rw [decide_eq_true (show sint.Z (W64 (j : Int)) < sint.Z (W64 (n1 : Int)) by omega)]
      simp only [ite_true]
      wp_auto
      ihave ⟨%L4, %hL4, Hbs, Hback2⟩ := arrBytes_slice b_ptr (W64 4) (W64 16) 4 rfl (by decide)
        (by decide) $$ Harr
      wp_apply wp_ReadAtLeast_br br rd _ _ _ (W64 4) (by rw [hL4]; exact Int.le_refl _)
        $$ [$Hpkg2 $Hown $Hbs] as %n5 %err5 ⟨%y4, %Hd5, Hbs, Hown⟩
      obtain ⟨-, hdl5, hiff5⟩ := Hd5
      rcases err5 with ei | _
      · -- an error
        wp_auto
        wp_for_post
        iapply HΦ
        iright
        isplitr
        · ipureintro; simp
        iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (varintEnc (W64 (n1 : Int)) ++ ((r1.map u32Le).flatten ++ (y4))))))
        simp only [List.append_assoc]
        iframe Hown
        iunfold ownAny
        iexists epaxos.ValidateOK.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7]) (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) rs is v0.IStatus'
        iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe AcceptorId Replica Instance Ballot IReplica IInstance IStatus
      have hy4 : y4.length = 4 := by
        have := hiff5.mp rfl
        have h4 : sint.Z (W64 4) = 4 := rfl
        omega
      obtain ⟨z0, z1, z2, z3, rfl⟩ := list4 y4 hy4
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
      wp_auto
      wload; wload; wload; wload
      ihave Harr := Hback2 $$ %_ %(by rfl) Hbs
      ihave %hisl := ownSlice_len _ _ _ $$ His
      have hisZ : sint.Z is.len = n1 := by
        have := slice_len_int _ _ hisl
        simp only [List.length_append, List.length_replicate] at this
        omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), hjZ,
        ← encoding.binary.leToU32_4 z0]
      wp_apply wp_store_slice_index is (j : Int) _ (leToU32 [z0, z1, z2, z3]) $$ [His] as His
      · iframe His; ipureintro; simp; omega
      have hset : (r1 ++ List.replicate (n1 - j) (zero_val w32)).set (j : Int).toNat
          (leToU32 [z0, z1, z2, z3]) = (r1 ++ [leToU32 [z0, z1, z2, z3]]) ++
            List.replicate (n1 - (j + 1)) (zero_val w32) := by
        rw [Int.toNat_natCast, ← hrl1, List.set_append_right _ _ (by omega), Nat.sub_self,
          show n1 - r1.length = (n1 - (r1.length + 1)) + 1 by omega, List.replicate_succ,
          List.set_cons_zero]
        simp
      rw [hset]
      wp_for_post
      rw [w64_succ]
      iframe
      iexists j + 1, r1 ++ [leToU32 [z0, z1, z2, z3]], _
      simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
        leToU32_le [z0, z1, z2, z3] rfl] at *
      iframe
      ipureintro
      refine ⟨by simp; omega, by omega⟩
    · rw [decide_eq_false (show ¬ sint.Z (W64 (j : Int)) < sint.Z (W64 (n1 : Int)) by omega)]
      have hjd' : n1 = j := by omega
      subst hjd'
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.sub_self, List.replicate_zero, List.append_nil]
      wp_auto
      -- the slice `iStatus`
      have hpre2 : ∀ (p : wmsg.ValidateOK) (t ext : List w8), (depsWf p.iReplica ∧ depsWf p.iInstance ∧ depsWf p.iStatus) →
          [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (varintEnc (W64 (n1 : Int)) ++ ((r1.map u32Le).flatten ++ (t))))) <+: Msg.body (.validateOK p) ++ ext →
          t <+: encLen p.iStatus.length ++ ((p.iStatus.map u32Le).flatten ++ (ext)) := by
        intro p t ext hw hp
        obtain ⟨hn', hu⟩ := hafter1 p _ ext hw (by simpa only [List.append_assoc] using hp)
        exact vok_deps_done p.iInstance r1 (by omega) _ _ hu
      ihave #Hn2 := nextIs_shift rd R ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (varintEnc (W64 (n1 : Int)) ++ ((r1.map u32Le).flatten)))))
        Msg.body _ varintEnc (fun _ => True) (fun m ext t hwf hp => by
          obtain ⟨p, rfl, hw⟩ := msg_validateOK m hwf
          exact varint_next _ (by have := hw.2.2; unfold depsWf at this; omega) _ _
            (hpre2 p t ext hw (by simpa only [List.append_assoc] using hp))) $$ Hnext
      try simp only [List.append_assoc] at *
      wp_apply hrv br rd _ $$ [$Hpkg $Hpkg2 $Hown $Hn2] as %x2 %err2 H2
      icases H2 with (⟨%he2, Hown⟩ | ⟨%he2, %d2, Hown⟩)
      rotate_left
      · -- an error
        rcases err2 with ei | _
        · wp_auto
          iapply HΦ
          iright
          isplitr
          · ipureintro; simp
          iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (varintEnc (W64 (n1 : Int)) ++ ((r1.map u32Le).flatten ++ (d2))))))
          simp only [List.append_assoc]
          iframe Hown
          iunfold ownAny
          iexists epaxos.ValidateOK.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7]) (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) rs is v0.IStatus'
          iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe AcceptorId Replica Instance Ballot IReplica IInstance IStatus
        · exact absurd rfl he2
      subst he2
      try simp only [List.append_assoc] at *
      ihave ⟨Hown, Hp2⟩ := nextIs_read br rd R _ Msg.body _ $$ [$Hnext $Hown]
      imod Hp2 with %Hp2
      obtain ⟨n2, hn2, hx2⟩ : ∃ n2 : Nat, n2 < 2 ^ 62 ∧ x2 = W64 (n2 : Int) := by
        obtain ⟨m, ext, hwf, hp⟩ := Hp2
        obtain ⟨p, rfl, hw⟩ := msg_validateOK m hwf
        have h2 := hpre2 p (varintEnc x2) ext hw (by simpa only [List.append_assoc] using hp)
        exact ⟨_, hw.2.2, (varint_head x2 _ (by have := hw.2.2; unfold depsWf at this; omega) [] _
          (by simpa only [List.append_assoc, List.append_nil] using h2)).1⟩
      subst hx2
      have hn2Z : sint.Z (W64 (n2 : Int)) = n2 := sint_Z_W64_length (by omega)
      wp_auto
      wp_apply (wp_slice_make2 (V := w32)) as %ss ⟨Hss, -⟩
      · ipureintro; omega
      (try wp_auto)
      have hsn2 : sint.nat (W64 (n2 : Int)) = n2 := by
        show (sint.Z (W64 (n2 : Int))).toNat = n2; rw [hn2Z]; simp
      rw [hsn2]
      have hafter2 : ∀ (p : wmsg.ValidateOK) (u ext : List w8), (depsWf p.iReplica ∧ depsWf p.iInstance ∧ depsWf p.iStatus) →
          [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (varintEnc (W64 (n1 : Int)) ++ ((r1.map u32Le).flatten ++ (varintEnc (W64 (n2 : Int)) ++ u))))) <+: Msg.body (.validateOK p) ++ ext →
          n2 = p.iStatus.length ∧ u <+: (p.iStatus.map u32Le).flatten ++ (ext) := by
        intro p u ext hw hp
        have h1 := hpre2 p _ ext hw hp
        obtain ⟨h2, h3⟩ := varint_head _ p.iStatus.length (by have := hw.2.2; unfold depsWf at this; omega) _ _
          (by simpa only [List.append_assoc] using h1)
        exact ⟨W64_nat_inj n2 p.iStatus.length (by omega) (by have := hw.2.2; unfold depsWf at this; omega) h2,
          by simpa only [List.append_assoc] using h3⟩
      ihave HL2 : (∃ (j : Nat) (r2 : List w32) (sv : GoSlice),
          "i" ∷ i_ptr ↦ W64 (j : Int) ∗
          "Hown" ∷ rdOwn br rd (R ++ ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (varintEnc (W64 (n1 : Int)) ++ ((r1.map u32Le).flatten ++ (varintEnc (W64 (n2 : Int)) ++ ((r2.map u32Le).flatten)))))))) ∗
          "Hss" ∷ ss ↦* (r2 ++ List.replicate (n2 - j) (zero_val w32)) ∗
          "bs" ∷ bs_ptr ↦ sv ∗
          "Harr" ∷ arrBytes b_ptr (W64 16) ∗
          "%Hinv2" ∷ ⌜r2.length = j ∧ j ≤ n2⌝ : IProp GF)
        $$ [i Hown Hss bs Harr]
      · iexists 0, [], _
        simp only [List.map_nil, List.flatten_nil, List.append_nil, Nat.sub_zero, List.nil_append,
          List.length_nil, List.append_assoc]
        iframe
        ipureintro; simp
      wp_for HL2
      obtain ⟨hrl2, hj2⟩ := Hinv2
      have hjZ : sint.Z (W64 (j : Int)) = j := sint_Z_W64_length (by omega)
      by_cases hlt : j < n2
      · rw [decide_eq_true (show sint.Z (W64 (j : Int)) < sint.Z (W64 (n2 : Int)) by omega)]
        simp only [ite_true]
        wp_auto
        ihave ⟨%L4, %hL4, Hbs, Hback2⟩ := arrBytes_slice b_ptr (W64 4) (W64 16) 4 rfl (by decide)
          (by decide) $$ Harr
        wp_apply wp_ReadAtLeast_br br rd _ _ _ (W64 4) (by rw [hL4]; exact Int.le_refl _)
          $$ [$Hpkg2 $Hown $Hbs] as %n5 %err5 ⟨%y4, %Hd5, Hbs, Hown⟩
        obtain ⟨-, hdl5, hiff5⟩ := Hd5
        rcases err5 with ei | _
        · -- an error
          wp_auto
          wp_for_post
          iapply HΦ
          iright
          isplitr
          · ipureintro; simp
          iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15] ++ (varintEnc (W64 (n0 : Int)) ++ ((r0.map u32Le).flatten ++ (varintEnc (W64 (n1 : Int)) ++ ((r1.map u32Le).flatten ++ (varintEnc (W64 (n2 : Int)) ++ ((r2.map u32Le).flatten ++ (y4))))))))
          simp only [List.append_assoc]
          iframe Hown
          iunfold ownAny
          iexists epaxos.ValidateOK.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7]) (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) rs is ss
          iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe AcceptorId Replica Instance Ballot IReplica IInstance IStatus
        have hy4 : y4.length = 4 := by
          have := hiff5.mp rfl
          have h4 : sint.Z (W64 4) = 4 := rfl
          omega
        obtain ⟨z0, z1, z2, z3, rfl⟩ := list4 y4 hy4
        rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
        wp_auto
        wload; wload; wload; wload
        ihave Harr := Hback2 $$ %_ %(by rfl) Hbs
        ihave %hssl := ownSlice_len _ _ _ $$ Hss
        have hssZ : sint.Z ss.len = n2 := by
          have := slice_len_int _ _ hssl
          simp only [List.length_append, List.length_replicate] at this
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), hjZ,
          ← encoding.binary.leToU32_4 z0]
        wp_apply wp_store_slice_index ss (j : Int) _ (leToU32 [z0, z1, z2, z3]) $$ [Hss] as Hss
        · iframe Hss; ipureintro; simp; omega
        have hset : (r2 ++ List.replicate (n2 - j) (zero_val w32)).set (j : Int).toNat
            (leToU32 [z0, z1, z2, z3]) = (r2 ++ [leToU32 [z0, z1, z2, z3]]) ++
              List.replicate (n2 - (j + 1)) (zero_val w32) := by
          rw [Int.toNat_natCast, ← hrl2, List.set_append_right _ _ (by omega), Nat.sub_self,
            show n2 - r2.length = (n2 - (r2.length + 1)) + 1 by omega, List.replicate_succ,
            List.set_cons_zero]
          simp
        rw [hset]
        wp_for_post
        rw [w64_succ]
        iframe
        iexists j + 1, r2 ++ [leToU32 [z0, z1, z2, z3]], _
        simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
          leToU32_le [z0, z1, z2, z3] rfl] at *
        iframe
        ipureintro
        refine ⟨by simp; omega, by omega⟩
      · rw [decide_eq_false (show ¬ sint.Z (W64 (j : Int)) < sint.Z (W64 (n2 : Int)) by omega)]
        have hjd' : n2 = j := by omega
        subst hjd'
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.sub_self, List.replicate_zero, List.append_nil]
        wp_auto
        iapply HΦ
        ileft
        isplitr
        · ipureintro; rfl
        iexists Msg.validateOK ⟨leToU32 [w0, w1, w2, w3], leToU32 [w4, w5, w6, w7], leToU32 [w8', w9, w10, w11], leToU32 [w12, w13, w14, w15], r0, r1, r2⟩
        isplitr
        · ipureintro
          refine ⟨rfl, show r0.length < 2 ^ 62 by omega, show r1.length < 2 ^ 62 by omega,
            show r2.length < 2 ^ 62 by omega⟩
        isplitl [Hown]
        · simp only [Msg.body, encValidateOK, encDeps, leToU32_le [w0, w1, w2, w3] rfl,
            leToU32_le [w4, w5, w6, w7] rfl, leToU32_le [w8', w9, w10, w11] rfl,
            leToU32_le [w12, w13, w14, w15] rfl,
            hrl0, hrl1, hrl2, encLen_varint n0 (by omega), encLen_varint n1 (by omega),
            encLen_varint n2 (by omega), List.append_assoc]
          simp only [List.cons_append, List.nil_append]
          iexact Hown
        iunfold ownMsg, ownValidateOK
        iexists rs, is, ss
        isplitl [AcceptorId Replica Instance Ballot IReplica IInstance IStatus]
        · iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe AcceptorId Replica Instance Ballot IReplica IInstance IStatus
        isplitl [Hrs]
        · iunfold ownDeps
          iexact Hrs
        isplitl [His]
        · iunfold ownDeps
          iexact His
        iunfold ownDeps
        iexact Hss

end heap
end Perennial.github_com.imdea_software.swiftpaxos_epaxos
