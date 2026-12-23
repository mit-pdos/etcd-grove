/-
`epaxos.PrepareReply`'s `Unmarshal` (internal to the wire package; EPaxos*'s, the part's own: after
`Deps`, `InitSeq` and `InitDeps`, read as `Seq` and `Deps` are).
-/
module

public import Proof.AbstractBullets
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.Marshal.EpaxosDecode
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.Marshal.EpaxosFixed

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -7% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode github_com.imdea_software.swiftpaxos_epaxos.kvs wmsg

attribute [local instance] GooseGlobalGS.gooseInvGS

theorem list21 {α} (d : List α) (h : d.length = 21) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20,
      d = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
        a19, a20] := by
  match d, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20], _ =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, rfl⟩

theorem msg_prepareReply (m : Msg) (h : m.kind = some MsgKind.prepareReply ∧ m.wf) :
    ∃ p, m = .prepareReply p ∧ cmdsWf p.command ∧ depsWf p.deps ∧ depsWf p.initDeps := by
  obtain ⟨hk, hw⟩ := h
  cases m <;> simp [Msg.kind] at hk
  exact ⟨_, rfl, hw⟩

/-- After all the expected `int32`s of a slice, the stream is the rest. -/
theorem pr_deps_done (ds rdd : List w32) (hl : rdd.length = ds.length) (t rest : List w8)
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
set_option maxRecDepth 4096

theorem epaxos.Unmarshal.spec_prepareReply : epaxos.Unmarshal.spec (GF := GF) MsgKind.prepareReply := by
  dsimp only [epaxos.Unmarshal.spec, MsgKind.ty]
  intro l br rd R
  wp_start as ⟨Hown, #Hnext, Hl⟩
  iunfold ownAny at Hl
  icases Hl with ⟨%v0, Hl⟩
  ihave ⟨Hl, %Hnn⟩ := typedPointsto_not_null_dup $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨AcceptorId, Replica, Instance, Ballot, VBallot, Status, Command, Seq, Deps,
    InitSeq, InitDeps, -⟩
  have hts : go.typeSetContains (go.GoType.PointerType bufio.Reader.ty) epaxos.byteReader.ty = true := by
    go_type_set
  wp_auto
  rw [hts]
  simp only [↓reduceIte]
  wp_auto
  ihave Hb := zero_array b_ptr (W64 21) 21 rfl 21 rfl $$ b
  ihave ⟨Hbs, Hback⟩ := array_slice_acc b_ptr _ (W64 21) (W64 21) 21 rfl
    (by simp only [List.length_replicate]; rfl) (by simp) (by simp) $$ Hb
  wp_apply wp_ReadAtLeast_br br rd R _ _ (W64 21) (by simp; decide) $$ [$Hpkg2 $Hown $Hbs]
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
    iframe AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps
  have hd21 : d.length = 21 := by
    have := hiff.mp rfl
    have h16 : sint.Z (W64 21) = 21 := rfl
    simp only [List.length_take, List.length_replicate] at hdl; omega
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, rfl⟩ :=
    list21 d hd21
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.take_replicate,
    List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil, Nat.min_self]
  wp_auto
  wload; wload; wload; wload; wload; wload; wload; wload; wload; wload
  wload; wload; wload; wload; wload; wload; wload; wload; wload; wload; wload
  rw [← encoding.binary.leToU32_4 w0, ← encoding.binary.leToU32_4 w4,
    ← encoding.binary.leToU32_4 w8', ← encoding.binary.leToU32_4 w12,
    ← encoding.binary.leToU32_4 w16]
  -- the commands' count
  have hdr : ∀ (p : wmsg.PrepareReply) (t ext : List w8),
      [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ t <+:
        Msg.body (.prepareReply p) ++ ext →
      t <+: encLen p.command.length ++ ((p.command.map encCommand).flatten ++ u32Le p.seq ++
        encDeps p.deps ++ (u32Le p.initSeq ++ encDeps p.initDeps ++ ext)) := by
    intro p t ext hp
    simp only [Msg.body, encPrepareReply, encCmds] at hp
    exact pfx_skip (P := [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20])
      (P' := u32Le p.acceptorId ++ u32Le p.replica ++ u32Le p.inst ++ u32Le p.ballot ++
        u32Le p.vballot ++ [p.status])
      (by simp [u32Le_length]) (by simpa only [List.append_assoc, List.cons_append, List.singleton_append] using hp)
  ihave #Hn1 := nextIs_shift rd R [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] Msg.body _ varintEnc (fun _ => True) (fun m ext t hwf hp => by
      obtain ⟨p, rfl, hc, -, -⟩ := msg_prepareReply m hwf
      exact varint_next _ (by unfold cmdsWf at hc; omega) _ _ (hdr p t ext hp)) $$ Hnext
  have hrv := epaxos.readVarint.wp_proofHolds (GF := GF)
  unfold epaxos.readVarint.spec at hrv
  wp_apply hrv br rd _ $$ [$Hpkg $Hpkg2 $Hown $Hn1] as %x %err1 H1
  icases H1 with (⟨%he1, Hown⟩ | ⟨%he1, %d1, Hown⟩)
  rotate_left
  · -- an error
    rcases err1 with ei | _
    · wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; simp
      iexists _ ++ d1
      simp only [List.append_assoc]
      iframe Hown
      iunfold ownAny
      iexists epaxos.PrepareReply.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7])
        (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) (leToU32 [w16, w17, w18, w19]) w20 v0.Command' v0.Seq' v0.Deps' v0.InitSeq' v0.InitDeps'
      iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps
    · exact absurd rfl he1
  subst he1
  rw [List.append_assoc]
  ihave ⟨Hown, Hp1⟩ := nextIs_read br rd R (_ ++ varintEnc x) Msg.body _ $$ [$Hnext $Hown]
  imod Hp1 with %Hp1
  obtain ⟨n, hn, hxn⟩ : ∃ n : Nat, n < 2 ^ 62 ∧ x = W64 (n : Int) := by
    obtain ⟨m, ext, hwf, hp⟩ := Hp1
    obtain ⟨p, rfl, hc, -, -⟩ := msg_prepareReply m hwf
    have := hdr p (varintEnc x) ext hp
    exact ⟨_, hc.1, (varint_head x _ (by unfold cmdsWf at hc; omega) [] _ (by simpa using this)).1⟩
  subst hxn
  have hnZ : sint.Z (W64 (n : Int)) = n := sint_Z_W64_length (by omega)
  wp_auto
  wp_apply (wp_slice_make2 (V := state.Command)) as %cs ⟨Hcs, -⟩
  · ipureintro; omega
  (try wp_auto)
  have hsn : sint.nat (W64 (n : Int)) = n := by
    show (sint.Z (W64 (n : Int))).toNat = n; rw [hnZ]; simp
  rw [hsn]
  -- after the header and the count, the stream is the commands, then the rest
  have hafter : ∀ (p : wmsg.PrepareReply) (u ext : List w8), cmdsWf p.command →
      [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++
        (varintEnc (W64 (n : Int)) ++ u) <+: Msg.body (.prepareReply p) ++ ext →
      n = p.command.length ∧
        u <+: (p.command.map encCommand).flatten ++ (u32Le p.seq ++ encDeps p.deps ++ (u32Le p.initSeq ++ encDeps p.initDeps ++ ext)) := by
    intro p u ext hc hp
    have h1 := hdr p _ ext hp
    obtain ⟨h2, h3⟩ := varint_head _ p.command.length (by unfold cmdsWf at hc; omega) _ _
      (by simpa only [List.append_assoc] using h1)
    refine ⟨W64_nat_inj n p.command.length (by omega) (by unfold cmdsWf at hc; omega) h2, ?_⟩
    simpa only [List.append_assoc] using h3
  ihave HL : (∃ (j : Nat) (rdc : List WCmd) (vsd : List state.Command),
      "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "Hown" ∷ rdOwn br rd (R ++ ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ (varintEnc (W64 (n : Int)) ++ (rdc.map encCommand).flatten))) ∗
      "Hcs" ∷ cs ↦* (vsd ++ List.replicate (n - j) (zero_val state.Command)) ∗
      "#Hcl" ∷ ([∗list] k ↦ c ∈ vsd, ∃ wc, ⌜rdc[k]? = some wc⌝ ∗ cmdOk c wc) ∗
      "%Hinv" ∷ ⌜rdc.length = j ∧ vsd.length = j ∧ j ≤ n ∧ ∀ c ∈ rdc, cmdWf c⌝ : IProp GF)
    $$ [i Hown Hcs]
  · iexists 0, [], []
    simp only [List.map_nil, List.flatten_nil, List.append_nil, Nat.sub_zero, List.nil_append,
      List.length_nil]
    iframe
    isplit
    · iempintro
    ipureintro; simp
  wp_for HL
  obtain ⟨hrl, hvl, hjn, hrw⟩ := Hinv
  have hjZ : sint.Z (W64 (j : Int)) = j := sint_Z_W64_length (by omega)
  by_cases hlt : j < n
  · rw [decide_eq_true (show sint.Z (W64 (j : Int)) < sint.Z (W64 (n : Int)) by omega)]
    simp only [ite_true]
    wp_auto
    ihave %hcsl := ownSlice_len _ _ _ $$ Hcs
    have hcsZ : sint.Z cs.len = n := by
      have := slice_len_int _ _ hcsl; simp only [List.length_append, List.length_replicate] at this
      omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
    rw [hjZ]
    have hlk : (vsd ++ List.replicate (n - j) (zero_val state.Command))[(j : Int).toNat]? =
        some (zero_val state.Command) := by
      rw [Int.toNat_natCast, List.getElem?_append_right (by omega), hvl, Nat.sub_self]
      rw [List.getElem?_replicate, if_pos (by omega)]
    ihave ⟨Hc, Hcback⟩ := ownSlice_elem_acc (j : Int) _ cs _ _ (by omega) hlk $$ Hcs
    -- the next command's stream fact
    ihave #Hn2 := nextIs_shift rd R ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ (varintEnc (W64 (n : Int)) ++ (rdc.map encCommand).flatten)) Msg.body _
      encCommand cmdWf (fun m ext t hwf hp => by
        obtain ⟨p, rfl, hc, -, -⟩ := msg_prepareReply m hwf
        obtain ⟨hn', hu⟩ := hafter p _ ext hc (by simpa only [List.append_assoc] using hp)
        exact cmds_next p.command rdc hc.2 hrw (by omega) t _ hu) $$ Hnext
    ihave #Hst : pkgInit_state $$ []
    · iPkgInit
    wp_apply state.Command.Unmarshal.wp_proofHolds _ _ br rd _
      $$ [$Hst $Hpkg2 $Hown $Hn2 $Hc] as %e2 H2
    icases H2 with (⟨%he2, %wc, %hwc, Hown, %cv, Hc, #Hcok⟩ | ⟨%he2, %d2, Hown, %cv, Hc⟩)
    rotate_left
    · -- an error
      rcases e2 with ei | _
      · wp_auto
        wp_for_post
        iapply HΦ
        iright
        isplitr
        · ipureintro; simp
        iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++
          (varintEnc (W64 (n : Int)) ++ (rdc.map encCommand).flatten)) ++ d2
        simp only [List.append_assoc]
        iframe Hown
        iunfold ownAny
        iexists epaxos.PrepareReply.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7])
          (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) (leToU32 [w16, w17, w18, w19]) w20 cs v0.Seq' v0.Deps' v0.InitSeq' v0.InitDeps'
        iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iNamed Seq; iNamed Deps
        iframe AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps
      · exact absurd rfl he2
    subst he2
    ihave Hcs := Hcback $$ Hc
    have hset : (vsd ++ List.replicate (n - j) (zero_val state.Command)).set (j : Int).toNat cv =
        (vsd ++ [cv]) ++ List.replicate (n - (j + 1)) (zero_val state.Command) := by
      rw [Int.toNat_natCast, ← hvl, List.set_append_right _ _ (by omega), Nat.sub_self,
        show n - vsd.length = (n - (vsd.length + 1)) + 1 by omega, List.replicate_succ,
        List.set_cons_zero]
      simp
    rw [hset]
    ihave #Hcl' := cmds_snoc vsd rdc (by omega) cv wc $$ [$Hcl $Hcok]
    wp_auto
    wp_for_post
    rw [w64_succ]
    iframe
    iexists j + 1, rdc ++ [wc], vsd ++ [cv]
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at *
    iframe
    isplitl []
    · iexact Hcl'
    ipureintro
    refine ⟨by simp; omega, by simp; omega, by omega, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hrw c h
    · simp at h; subst h; exact hwc
  · rw [decide_eq_false (show ¬ sint.Z (W64 (j : Int)) < sint.Z (W64 (n : Int)) by omega)]
    have hjn' : n = j := by omega
    subst hjn'
    simp only [decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.sub_self, List.replicate_zero, List.append_nil]
    wp_auto
    ihave Hb := Hback $$ %_ %(by simp) Hbs
    ihave Harr := arrBytes_intro b_ptr (W64 21) _ (by simp; rfl) $$ Hb
    -- Seq
    ihave ⟨%L4, %hL4, Hbs, Hback⟩ := arrBytes_slice b_ptr (W64 4) (W64 21) 4 rfl (by decide)
      (by decide) $$ Harr
    wp_apply wp_ReadAtLeast_br br rd _ _ _ (W64 4) (by rw [hL4]; exact Int.le_refl _) $$ [$Hpkg2 $Hown $Hbs]
      as %n3 %err3 ⟨%s4, %Hd3, Hbs, Hown⟩
    obtain ⟨-, hdl3, hiff3⟩ := Hd3
    rcases err3 with ei | _
    · -- an error
      wp_auto
      iapply HΦ
      iright
      isplitr
      · ipureintro; simp
      iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++
          (varintEnc (W64 (n : Int)) ++ (rdc.map encCommand).flatten)) ++ s4
      simp only [List.append_assoc]
      iframe Hown
      iunfold ownAny
      iexists epaxos.PrepareReply.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7])
        (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) (leToU32 [w16, w17, w18, w19]) w20 cs v0.Seq' v0.Deps' v0.InitSeq' v0.InitDeps'
      iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iNamed Seq; iNamed Deps
      iframe AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps
    have hs4 : s4.length = 4 := by
      have := hiff3.mp rfl
      have h4 : sint.Z (W64 4) = 4 := rfl
      omega
    obtain ⟨x0, x1, x2, x3, rfl⟩ := list4 s4 hs4
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
    wp_auto
    wload; wload; wload; wload
    rw [← encoding.binary.leToU32_4 x0]
    -- after the commands and Seq
    have hafter2 : ∀ (p : wmsg.PrepareReply) (u ext : List w8), cmdsWf p.command →
        [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++
          (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++ ([x0, x1, x2, x3] ++ u)))
          <+: Msg.body (.prepareReply p) ++ ext →
        rdc = p.command ∧ u <+: encDeps p.deps ++ (u32Le p.initSeq ++ encDeps p.initDeps ++ ext) := by
      intro p u ext hc hp
      obtain ⟨hn', hu⟩ := hafter p _ ext hc hp
      obtain ⟨h1, h2⟩ := cmds_done p.command rdc hc.2 hrw (by omega) _ _ hu
      exact ⟨h1, pfx_skip (P := [x0, x1, x2, x3]) (P' := u32Le p.seq) (by simp [u32Le_length])
        (by simpa only [List.append_assoc] using h2)⟩
    ihave #Hn3 := nextIs_shift rd R ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++ [x0, x1, x2, x3])))
      Msg.body _ varintEnc (fun _ => True) (fun m ext t hwf hp => by
        obtain ⟨p, rfl, hc, hd, -⟩ := msg_prepareReply m hwf
        obtain ⟨-, h2⟩ := hafter2 p t ext hc (by simpa only [List.append_assoc] using hp)
        exact varint_next p.deps.length (by unfold depsWf at hd; omega) t
          ((p.deps.map u32Le).flatten ++ (u32Le p.initSeq ++ encDeps p.initDeps ++ ext))
          (by simpa only [encDeps, List.append_assoc] using h2)) $$ Hnext
    simp only [List.append_assoc] at *
    wp_apply hrv br rd _ $$ [$Hpkg $Hpkg2 $Hown $Hn3] as %y %err4 H4
    icases H4 with (⟨%he4, Hown⟩ | ⟨%he4, %d4, Hown⟩)
    rotate_left
    · -- an error
      rcases err4 with ei | _
      · wp_auto
        iapply HΦ
        iright
        isplitr
        · ipureintro; simp
        iexists [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++
          (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++ ([x0, x1, x2, x3] ++ d4)))
        simp only [List.append_assoc]
        iframe Hown
        iunfold ownAny
        iexists epaxos.PrepareReply.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7])
          (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) (leToU32 [w16, w17, w18, w19]) w20 cs (leToU32 [x0, x1, x2, x3])
          v0.Deps' v0.InitSeq' v0.InitDeps'
        iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iNamed Deps
        iframe AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps
      · exact absurd rfl he4
    subst he4
    rw [List.append_assoc R]
    ihave ⟨Hown, Hp4⟩ := nextIs_read br rd R _ Msg.body _ $$ [$Hnext $Hown]
    imod Hp4 with %Hp4
    obtain ⟨nd, hnd, hyn⟩ : ∃ nd : Nat, nd < 2 ^ 62 ∧ y = W64 (nd : Int) := by
      obtain ⟨m, ext, hwf, hp⟩ := Hp4
      obtain ⟨p, rfl, hc, hd, -⟩ := msg_prepareReply m hwf
      obtain ⟨-, h2⟩ := hafter2 p (varintEnc y) ext hc (by simpa only [List.append_assoc] using hp)
      unfold encDeps at h2
      exact ⟨_, hd, (varint_head y _ (by unfold depsWf at hd; omega) [] _
        (by simpa only [List.append_assoc, List.append_nil] using h2)).1⟩
    subst hyn
    have hndZ : sint.Z (W64 (nd : Int)) = nd := sint_Z_W64_length (by omega)
    wp_auto
    wp_apply (wp_slice_make2 (V := w32)) as %ds ⟨Hds, -⟩
    · ipureintro; omega
    (try wp_auto)
    have hsnd : sint.nat (W64 (nd : Int)) = nd := by
      show (sint.Z (W64 (nd : Int))).toNat = nd; rw [hndZ]; simp
    rw [hsnd]
    ihave HL2 : (∃ (j : Nat) (rdd : List w32) (L : List w8),
        "i" ∷ i_ptr ↦ W64 (j : Int) ∗
        "Hown" ∷ rdOwn br rd (R ++ ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++
          ([x0, x1, x2, x3] ++ (varintEnc (W64 (nd : Int)) ++ (rdd.map u32Le).flatten)))))) ∗
        "Hds" ∷ ds ↦* (rdd ++ List.replicate (nd - j) (zero_val w32)) ∗
        "Hbs" ∷ slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) b_ptr) (W64 4 - W64 0) (W64 21 - W64 0) ↦* L ∗
        "%Hinv2" ∷ ⌜rdd.length = j ∧ j ≤ nd ∧ L.length = 4⌝ : IProp GF)
      $$ [i Hown Hds Hbs]
    · iexists 0, [], _
      simp only [List.map_nil, List.flatten_nil, List.append_nil, Nat.sub_zero, List.nil_append,
        List.length_nil, List.append_assoc]
      iframe
      ipureintro; simp
    wp_for HL2
    obtain ⟨hrdl, hjd, hLl⟩ := Hinv2
    have hjZ2 : sint.Z (W64 (j : Int)) = j := sint_Z_W64_length (by omega)
    by_cases hlt2 : j < nd
    · rw [decide_eq_true (show sint.Z (W64 (j : Int)) < sint.Z (W64 (nd : Int)) by omega)]
      simp only [ite_true]
      wp_auto
      wp_apply wp_ReadAtLeast_br br rd _ _ _ (W64 4) (by rw [hLl]; exact Int.le_refl _)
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
        iexists [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++
          (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++ ([x0, x1, x2, x3] ++
            (varintEnc (W64 (nd : Int)) ++ ((rdd.map u32Le).flatten ++ y4)))))
        simp only [List.append_assoc]
        iframe Hown
        iunfold ownAny
        iexists epaxos.PrepareReply.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7])
          (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) (leToU32 [w16, w17, w18, w19]) w20 cs (leToU32 [x0, x1, x2, x3])
          ds v0.InitSeq' v0.InitDeps'
        iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps
      have hy4 : y4.length = 4 := by
        have := hiff5.mp rfl
        have h4 : sint.Z (W64 4) = 4 := rfl
        omega
      obtain ⟨z0, z1, z2, z3, rfl⟩ := list4 y4 hy4
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
      wp_auto
      wload; wload; wload; wload
      ihave %hdsl := ownSlice_len _ _ _ $$ Hds
      have hdsZ : sint.Z ds.len = nd := by
        have := slice_len_int _ _ hdsl
        simp only [List.length_append, List.length_replicate] at this
        omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), hjZ2,
        ← encoding.binary.leToU32_4 z0]
      wp_apply wp_store_slice_index ds (j : Int) _ (leToU32 [z0, z1, z2, z3]) $$ [Hds] as Hds
      · iframe Hds; ipureintro; simp; omega
      have hset2 : (rdd ++ List.replicate (nd - j) (zero_val w32)).set (j : Int).toNat
          (leToU32 [z0, z1, z2, z3]) = (rdd ++ [leToU32 [z0, z1, z2, z3]]) ++
            List.replicate (nd - (j + 1)) (zero_val w32) := by
        rw [Int.toNat_natCast, ← hrdl, List.set_append_right _ _ (by omega), Nat.sub_self,
          show nd - rdd.length = (nd - (rdd.length + 1)) + 1 by omega, List.replicate_succ,
          List.set_cons_zero]
        simp
      rw [hset2]
      wp_for_post
      rw [w64_succ]
      iframe
      iexists j + 1, rdd ++ [leToU32 [z0, z1, z2, z3]], [z0, z1, z2, z3]
      simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
        leToU32_le [z0, z1, z2, z3] rfl] at *
      iframe
      ipureintro
      refine ⟨by simp; omega, by omega, rfl⟩
    · rw [decide_eq_false (show ¬ sint.Z (W64 (j : Int)) < sint.Z (W64 (nd : Int)) by omega)]
      have hjd' : nd = j := by omega
      subst hjd'
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.sub_self, List.replicate_zero, List.append_nil]
      wp_auto
      -- InitSeq
      wp_apply wp_ReadAtLeast_br br rd _ _ _ (W64 4) (by rw [hLl]; exact Int.le_refl _)
        $$ [$Hpkg2 $Hown $Hbs] as %n6 %err6 ⟨%q4, %Hd6, Hbs, Hown⟩
      obtain ⟨-, hdl6, hiff6⟩ := Hd6
      rcases err6 with ei | _
      · -- an error
        wp_auto
        iapply HΦ
        iright
        isplitr
        · ipureintro; simp
        iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++ ([x0, x1, x2, x3] ++ (varintEnc (W64 (nd : Int)) ++ ((rdd.map u32Le).flatten ++ (q4)))))))
        simp only [List.append_assoc]
        iframe Hown
        iunfold ownAny
        iexists epaxos.PrepareReply.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7])
            (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) (leToU32 [w16, w17, w18, w19]) w20 cs (leToU32 [x0, x1, x2, x3]) ds v0.InitSeq' v0.InitDeps'
        iapply typedPointsto_combine _ _ _ Hnn
        simp only [TypedPointsto.typedPointstoDef]
        iframe AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps
      have hq4 : q4.length = 4 := by
        have := hiff6.mp rfl
        have h4 : sint.Z (W64 4) = 4 := rfl
        omega
      obtain ⟨q0, q1, q2, q3, rfl⟩ := list4 q4 hq4
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
      wp_auto
      wload; wload; wload; wload
      rw [← encoding.binary.leToU32_4 q0]
      -- after the deps and InitSeq
      have hafter3 : ∀ (p : wmsg.PrepareReply) (u ext : List w8), cmdsWf p.command → depsWf p.deps →
          [w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++ ([x0, x1, x2, x3] ++ (varintEnc (W64 (nd : Int)) ++ ((rdd.map u32Le).flatten ++ ([q0, q1, q2, q3] ++ (u)))))))
            <+: Msg.body (.prepareReply p) ++ ext →
          u <+: encDeps p.initDeps ++ ext := by
        intro p u ext hc hd hp
        obtain ⟨-, h2⟩ := hafter2 p _ ext hc (by simpa only [List.append_assoc] using hp)
        unfold encDeps at h2
        obtain ⟨h3, h4⟩ := varint_head _ p.deps.length (by unfold depsWf at hd; omega) _ _
          (by simpa only [List.append_assoc] using h2)
        have hnd : nd = p.deps.length :=
          W64_nat_inj nd p.deps.length (by omega) (by unfold depsWf at hd; omega) h3
        have h5 := pr_deps_done p.deps rdd (by omega) _ _ (by simpa only [List.append_assoc] using h4)
        exact pfx_skip (P := [q0, q1, q2, q3]) (P' := u32Le p.initSeq) (by simp [u32Le_length])
          (by simpa only [encDeps, List.append_assoc] using h5)
      ihave #Hn5 := nextIs_shift rd R ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++ ([x0, x1, x2, x3] ++ (varintEnc (W64 (nd : Int)) ++ ((rdd.map u32Le).flatten ++ ([q0, q1, q2, q3])))))))
        Msg.body _ varintEnc (fun _ => True) (fun m ext t hwf hp => by
          obtain ⟨p, rfl, hc, hd, hid⟩ := msg_prepareReply m hwf
          have h2 := hafter3 p t ext hc hd (by simpa only [List.append_assoc] using hp)
          exact varint_next p.initDeps.length (by unfold depsWf at hid; omega) t
            ((p.initDeps.map u32Le).flatten ++ ext) (by simpa only [encDeps, List.append_assoc] using h2)) $$ Hnext
      try simp only [List.append_assoc] at *
      wp_apply hrv br rd _ $$ [$Hpkg $Hpkg2 $Hown $Hn5] as %y5 %err7 H7
      icases H7 with (⟨%he7, Hown⟩ | ⟨%he7, %d7, Hown⟩)
      rotate_left
      · -- an error
        rcases err7 with ei | _
        · wp_auto
          iapply HΦ
          iright
          isplitr
          · ipureintro; simp
          iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++ ([x0, x1, x2, x3] ++ (varintEnc (W64 (nd : Int)) ++ ((rdd.map u32Le).flatten ++ ([q0, q1, q2, q3] ++ (d7))))))))
          simp only [List.append_assoc]
          iframe Hown
          iunfold ownAny
          iexists epaxos.PrepareReply.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7])
              (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) (leToU32 [w16, w17, w18, w19]) w20 cs (leToU32 [x0, x1, x2, x3]) ds (leToU32 [q0, q1, q2, q3]) v0.InitDeps'
          iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps
        · exact absurd rfl he7
      subst he7
      try simp only [List.append_assoc] at *
      ihave ⟨Hown, Hp7⟩ := nextIs_read br rd R _ Msg.body _ $$ [$Hnext $Hown]
      imod Hp7 with %Hp7
      obtain ⟨ni, hni, hyi⟩ : ∃ ni : Nat, ni < 2 ^ 62 ∧ y5 = W64 (ni : Int) := by
        obtain ⟨m, ext, hwf, hp⟩ := Hp7
        obtain ⟨p, rfl, hc, hd, hid⟩ := msg_prepareReply m hwf
        have h2 := hafter3 p (varintEnc y5) ext hc hd (by simpa only [List.append_assoc] using hp)
        unfold encDeps at h2
        exact ⟨_, hid, (varint_head y5 _ (by unfold depsWf at hid; omega) [] _
          (by simpa only [List.append_assoc, List.append_nil] using h2)).1⟩
      subst hyi
      have hniZ : sint.Z (W64 (ni : Int)) = ni := sint_Z_W64_length (by omega)
      wp_auto
      wp_apply (wp_slice_make2 (V := w32)) as %ids ⟨Hids, -⟩
      · ipureintro; omega
      (try wp_auto)
      have hsni : sint.nat (W64 (ni : Int)) = ni := by
        show (sint.Z (W64 (ni : Int))).toNat = ni; rw [hniZ]; simp
      rw [hsni]
      ihave HL3 : (∃ (j : Nat) (rdi : List w32) (L : List w8) (sv : GoSlice),
          "i" ∷ i_ptr ↦ W64 (j : Int) ∗
          "Hown" ∷ rdOwn br rd (R ++ ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++ ([x0, x1, x2, x3] ++ (varintEnc (W64 (nd : Int)) ++ ((rdd.map u32Le).flatten ++ ([q0, q1, q2, q3] ++ (varintEnc (W64 (ni : Int)) ++ ((rdi.map u32Le).flatten)))))))))) ∗
          "Hids" ∷ ids ↦* (rdi ++ List.replicate (ni - j) (zero_val w32)) ∗
          "bs" ∷ bs_ptr ↦ sv ∗
          "Hbs" ∷ slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) b_ptr) (W64 4 - W64 0) (W64 21 - W64 0) ↦* L ∗
          "%Hinv3" ∷ ⌜rdi.length = j ∧ j ≤ ni ∧ L.length = 4⌝ : IProp GF)
        $$ [i Hown Hids bs Hbs]
      · iexists 0, [], _, _
        simp only [List.map_nil, List.flatten_nil, List.append_nil, Nat.sub_zero, List.nil_append,
          List.length_nil, List.append_assoc]
        iframe
        ipureintro; simp
      wp_for HL3
      obtain ⟨hril, hji, hLl3⟩ := Hinv3
      have hjZ3 : sint.Z (W64 (j : Int)) = j := sint_Z_W64_length (by omega)
      by_cases hlt3 : j < ni
      · rw [decide_eq_true (show sint.Z (W64 (j : Int)) < sint.Z (W64 (ni : Int)) by omega)]
        simp only [ite_true]
        wp_auto
        wp_apply wp_ReadAtLeast_br br rd _ _ _ (W64 4) (by rw [hLl3]; exact Int.le_refl _)
          $$ [$Hpkg2 $Hown $Hbs] as %n8 %err8 ⟨%y4, %Hd8, Hbs, Hown⟩
        obtain ⟨-, hdl8, hiff8⟩ := Hd8
        rcases err8 with ei | _
        · -- an error
          wp_auto
          wp_for_post
          iapply HΦ
          iright
          isplitr
          · ipureintro; simp
          iexists ([w0, w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20] ++ (varintEnc (W64 (n : Int)) ++ ((rdc.map encCommand).flatten ++ ([x0, x1, x2, x3] ++ (varintEnc (W64 (nd : Int)) ++ ((rdd.map u32Le).flatten ++ ([q0, q1, q2, q3] ++ (varintEnc (W64 (ni : Int)) ++ ((rdi.map u32Le).flatten ++ (y4))))))))))
          simp only [List.append_assoc]
          iframe Hown
          iunfold ownAny
          iexists epaxos.PrepareReply.mk (leToU32 [w0, w1, w2, w3]) (leToU32 [w4, w5, w6, w7])
              (leToU32 [w8', w9, w10, w11]) (leToU32 [w12, w13, w14, w15]) (leToU32 [w16, w17, w18, w19]) w20 cs (leToU32 [x0, x1, x2, x3]) ds (leToU32 [q0, q1, q2, q3]) ids
          iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps
        have hy4 : y4.length = 4 := by
          have := hiff8.mp rfl
          have h4 : sint.Z (W64 4) = 4 := rfl
          omega
        obtain ⟨z0, z1, z2, z3, rfl⟩ := list4 y4 hy4
        rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
        wp_auto
        wload; wload; wload; wload
        ihave %hidsl := ownSlice_len _ _ _ $$ Hids
        have hidsZ : sint.Z ids.len = ni := by
          have := slice_len_int _ _ hidsl
          simp only [List.length_append, List.length_replicate] at this
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), hjZ3,
          ← encoding.binary.leToU32_4 z0]
        wp_apply wp_store_slice_index ids (j : Int) _ (leToU32 [z0, z1, z2, z3]) $$ [Hids] as Hids
        · iframe Hids; ipureintro; simp; omega
        have hset3 : (rdi ++ List.replicate (ni - j) (zero_val w32)).set (j : Int).toNat
            (leToU32 [z0, z1, z2, z3]) = (rdi ++ [leToU32 [z0, z1, z2, z3]]) ++
              List.replicate (ni - (j + 1)) (zero_val w32) := by
          rw [Int.toNat_natCast, ← hril, List.set_append_right _ _ (by omega), Nat.sub_self,
            show ni - rdi.length = (ni - (rdi.length + 1)) + 1 by omega, List.replicate_succ,
            List.set_cons_zero]
          simp
        rw [hset3]
        wp_for_post
        rw [w64_succ]
        iframe
        iexists j + 1, rdi ++ [leToU32 [z0, z1, z2, z3]], [z0, z1, z2, z3], _
        simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
          leToU32_le [z0, z1, z2, z3] rfl] at *
        iframe
        ipureintro
        refine ⟨by simp; omega, by omega, rfl⟩
      · rw [decide_eq_false (show ¬ sint.Z (W64 (j : Int)) < sint.Z (W64 (ni : Int)) by omega)]
        have hji' : ni = j := by omega
        subst hji'
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.sub_self, List.replicate_zero, List.append_nil]
        wp_auto
        iapply HΦ
        ileft
        isplitr
        · ipureintro; rfl
        iexists Msg.prepareReply ⟨leToU32 [w0, w1, w2, w3], leToU32 [w4, w5, w6, w7],
          leToU32 [w8', w9, w10, w11], leToU32 [w12, w13, w14, w15], leToU32 [w16, w17, w18, w19], w20, rdc,
          leToU32 [x0, x1, x2, x3], rdd, leToU32 [q0, q1, q2, q3], rdi⟩
        isplitr
        · ipureintro
          refine ⟨rfl, ⟨show rdc.length < 2 ^ 62 by omega, hrw⟩, show rdd.length < 2 ^ 62 by omega,
            show rdi.length < 2 ^ 62 by omega⟩
        isplitl [Hown]
        · simp only [Msg.body, encPrepareReply, encCmds, encDeps, leToU32_le [w0, w1, w2, w3] rfl,
            leToU32_le [w4, w5, w6, w7] rfl, leToU32_le [w8', w9, w10, w11] rfl,
            leToU32_le [w12, w13, w14, w15] rfl, leToU32_le [w16, w17, w18, w19] rfl, leToU32_le [x0, x1, x2, x3] rfl,
            leToU32_le [q0, q1, q2, q3] rfl,
            hrl, hrdl, hril, encLen_varint n (by omega), encLen_varint nd (by omega),
            encLen_varint ni (by omega), List.append_assoc]
          simp only [List.cons_append, List.nil_append]
          iexact Hown
        iunfold ownMsg, ownPrepareReply
        iexists cs, ds, ids
        isplitl [AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps]
        · iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe AcceptorId Replica Instance Ballot VBallot Status Command Seq Deps InitSeq InitDeps
        isplitl [Hcs]
        · iunfold ownCmds
          iexists vsd
          iframe Hcs Hcl
          ipureintro; show vsd.length = rdc.length; omega
        isplitl [Hds]
        · iunfold ownDeps
          iexact Hds
        iunfold ownDeps
        iexact Hids

end heap
end Perennial.github_com.imdea_software.swiftpaxos_epaxos
