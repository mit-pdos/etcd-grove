/-
**`PbCodecOk` at `raftpb.Message`'s registered instance, but for the decoder** (#37 S5, 2026-12-03;
`notes/decisions.md`, "raft's `Message` carrier: recursive"): the contract `pbRegistryOk` claims of every registered
type (`PbCodecOk.lean`), reduced at `pbMessageC` (`PerTypeMessage.lean`) to its `PbModelUnmarshal` conjunct
(`pbMessageC_unmarshalOk`), from the generated methods' proved specs (`raftpb/Message__PbModel*.lean`).

- **The witness** is `msgCodecFresh`: `msgFresh` (the flag of the message's `pbMsg` invariant set to its size, and
  every nested level's, recursively: entries, snapshot, metadata, conf state, responses; `PbMsgEnc.lean`) with
  `sync/atomic`'s initialization (a cached append calls the nested levels' `PbModelSize`, which load their caches
  atomically), as walpb `Snapshot`'s `snapCodecFresh`.
- **The frozen message** (`pbMessageC`'s `roC`, `msgRoC`) is the methods' `msgOwnCC` at `□` (`msgRoC_msgOwnCC`).
- **Clone**: the message merged into the empty one is itself (`msgFMerge_empty`), frozen by `msgDecSt_freeze`;
  its responses' contents are not claimed by `msgPtsCC`, so the decoded content is taken with blank ones
  (`msgPtsCC_congr`), whose levels are valid.
- **Unmarshal** (`pbMessageC_unmarshalOk_of`, 2026-12-03, pb37-h-msgdec): `Message.PbModelUnmarshal` decodes
  into the blank message (its spec's `msgDecodeC`); the decoded content is taken with blank responses (as Clone's),
  of `msgDecode`'s wire content (`msgDecOk_of_decodeC`), at most twice the bytes (`msgDecodeC_size`,
  `msgSize_blankResps`, `PbMsgDecSize.lean`), its levels `ufWire` (`msgDecodeC_ufOk`); an encoding of a message
  that marshals (no responses) with valid unknown fields decodes back to exactly it (`msgDecodeC_msgEncC`,
  `PbMsgDecRt.lean`), so it succeeds and is the only content it can be.

`pbMessageC_codecOk` (from the six method specs) is `PbCodecOk pbMessageC`, closed over raft's `Link` in
`PbMessageCodecOkLinked.lean` (`pbMessageC_codecOk_linked`); `pbMessageC_codecOk_of` (the decoder's conjunct as a
hypothesis) is the step that proves the other conjuncts.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.PerTypeMessage
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelIsInit
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelIsNil
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelClone
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelUnmarshal
public import Proof.go_etcd_io.raft.v3.PbMsgDecRt
public import Proof.go_etcd_io.raft.v3.PbMsgDecSize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

theorem msgFMerge_empty (f : MsgFC) : msgFMerge msgFEmpty f = f := by
  rcases f with ⟨_, _, _, _, _, _, ents, _, _, sn, _, _, _, _⟩
  have he : ents.map (entMergeC entEmpty) = ents := by
    rw [show entMergeC entEmpty = id from funext entMergeC_empty, List.map_id]
  cases sn <;> simp [msgFMerge, msgFEmpty, snapMergeOpt, snapMergeC_empty, Option.or_none, he]

theorem blank_levels_ok : ∀ rs : List (Loc × MsgC),
    ∀ q ∈ respsLevels (rs.map fun r => (r.1, MsgC.blank)), ufWire q.1 q.2
  | [] => by intro q hq; simp [respsLevels] at hq
  | r :: rs => by
    intro q hq
    simp only [List.map_cons, respsLevels, List.mem_append] at hq
    rcases hq with hq | hq
    · simp [MsgC.blank, MsgC.levels, MsgFC.levels, snapLevels, respsLevels] at hq
      subst hq; exact ufWire_nil _
    · exact blank_levels_ok rs q hq

/-- **The decoded clone's content** (responses blank), pure facts. -/
theorem clone_pure (c c' : MsgC) (hf' : c'.f = c.f) (hr' : c'.resps.length = c.resps.length)
    (hfl : ∀ q ∈ c.f.levels, ufWire q.1 q.2) :
    (wireOf c.model = wireOf (MsgC.mk c'.f (c'.resps.map fun r => (r.1, MsgC.blank))).model ∧
      (c.model.resps = [] → (MsgC.mk c'.f (c'.resps.map fun r => (r.1, MsgC.blank))).model.resps = [])) ∧
    (∀ q ∈ (MsgC.mk c'.f (c'.resps.map fun r => (r.1, MsgC.blank))).levels, ufWire q.1 q.2) ∧
    (MsgMarshals c.model → MsgC.mk c'.f (c'.resps.map fun r => (r.1, MsgC.blank)) = c) := by
  rcases c with ⟨f, rs⟩
  rcases c' with ⟨f', rs'⟩
  simp only [MsgC.f, MsgC.resps] at hf' hr' hfl
  subst hf'
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · intro h
    simp only [MsgC.model, MsgC.resps, List.map_eq_nil_iff] at h ⊢
    subst h
    simp only [List.length_nil, List.length_eq_zero_iff] at hr'
    subst hr'
    rfl
  · intro q hq
    simp only [MsgC.levels, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hfl q hq
    · exact blank_levels_ok _ q hq
  · intro hm
    simp only [MsgMarshals, MsgC.model, MsgC.resps, List.map_eq_nil_iff] at hm
    subst hm
    simp only [List.length_nil, List.length_eq_zero_iff] at hr'
    subst hr'
    rfl

/-- A decoded message's own levels are `ufWire` (`msgUfOk`, as `msgDecodeC_ufOk` leaves them). -/
theorem msgUfOk_levels {t : MsgT} (h : msgUfOk t) : ∀ q ∈ t.f.levels, ufWire q.1 q.2 := by
  obtain ⟨h0, he, hs⟩ := h
  intro q hq
  simp only [MsgFC.levels, List.mem_append, List.mem_cons, List.mem_map] at hq
  rcases hq with (rfl | ⟨e, hm, rfl⟩) | hq
  · exact h0
  · exact he e hm
  · rcases hsn : t.f.snapshot with _ | s
    · simp [hsn, snapLevels] at hq
    · rw [hsn] at hq
      obtain ⟨hs0, hm⟩ := hs s hsn
      simp only [snapLevels, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hs0
      · rcases hmd : s.metadata with _ | m
        · simp [hmd, metaLevels] at hq
        · rw [hmd] at hq
          obtain ⟨hm0, hcs⟩ := hm m hmd
          simp only [metaLevels, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hm0
          · rcases hc : m.confState with _ | cs
            · simp [hc, csLevels] at hq
            · rw [hc] at hq
              simp only [csLevels, List.mem_singleton] at hq
              subst hq
              exact hcs cs hc

/-- **The round trip at a registered content**: an encoding of a message that marshals, with valid unknown
fields and below `2^63` bytes, decodes back to its own fields and no responses. -/
theorem msgDecodeC_enc_of (c₀ : MsgC) (hm : MsgMarshals c₀.model) (hu : ∀ q ∈ c₀.levels, ufWire q.1 q.2)
    (hl : (msgEncC c₀).length < 2 ^ 63) : c₀.resps = [] ∧ msgDecodeC (msgEncC c₀) = some (.mk c₀.f []) := by
  rcases c₀ with ⟨f, rs⟩
  have hrs : rs = [] := by
    simpa [MsgMarshals, MsgC.model, MsgC.resps] using hm
  subst hrs
  refine ⟨rfl, ?_⟩
  have hfu : ∀ q ∈ f.levels, ufWire q.1 q.2 := fun q hq => hu q (by simp [MsgC.levels, hq])
  have hs : f.size < 2 ^ 64 := by
    rw [msgEncC_length] at hl
    simp only [msgSize, respsSize] at hl
    omega
  exact msgDecodeC_msgEncC f hfu hs

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem csRoC_csPtsCC (p : Loc) (c : CSC) :
    csRoC (GF := GF) p c ⊢ csPtsCC p DFrac.discard c false := by
  unfold csRoC csPtsCC
  iintro ⟨%sv, %sl, %so, %sn, %pa, %Hnn, #HV, #Hv, #HL, #Hl, #HO, #Ho, #HN, #Hn, #HA, #cA, #Hpb⟩
  iexists sv, sl, so, sn, pa
  iframe HV Hv HL Hl HO Ho HN Hn HA cA Hpb
  ipureintro; exact ⟨Hnn, fun h => nomatch h⟩

theorem csOptC_csOptCC (p : Loc) (o : Option CSC) :
    csOptC (GF := GF) p o ⊢ csOptCC p DFrac.discard o := by
  rcases o with _ | c
  · simp only [csOptC, csOptCC]; iintro %H; ipureintro; exact H
  · simp only [csOptC, csOptCC]; iintro H; ileft; iapply csRoC_csPtsCC $$ H

theorem metaRoC_smPtsCC (p : Loc) (m : SnapMetaC) :
    metaRoC (GF := GF) p m ⊢ smPtsCC p DFrac.discard m := by
  unfold metaRoC smPtsCC
  iintro ⟨%pc, %pi, %pt, %Hnn, #HC, Hc, #HI, #cI, #HT, #cT, #Hpb⟩
  ihave Hc := csOptC_csOptCC _ _ $$ Hc
  iexists pc, pi, pt
  iframe HC Hc HI cI HT cT Hpb
  ipureintro; exact Hnn

theorem metaOptC_smOptCC (p : Loc) (o : Option SnapMetaC) :
    metaOptC (GF := GF) p o ⊢ smOptCC p DFrac.discard o := by
  rcases o with _ | m
  · simp only [metaOptC, smOptCC]; iintro %H; ipureintro; exact H
  · simp only [metaOptC, smOptCC]; iapply metaRoC_smPtsCC

theorem bytesC_bytesCC (ds : GoSlice) (o : Option (List w8)) :
    bytesC (GF := GF) ds o ⊢ bytesCC ds DFrac.discard o := by
  rcases o with _ | bs
  · simp only [bytesCC, bytesC]; iintro %H; ipureintro; exact H
  · simp only [bytesCC, bytesC]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; exact H

theorem snapRoC_ownSnapCC (p : Loc) (s : SnapC) :
    snapRoC (GF := GF) p s ⊢ ownSnapCC p DFrac.discard s := by
  unfold snapRoC ownSnapCC
  iintro ⟨%ds, %pm, %Hnn, #HD, #Hd, #HM, Hm, #Hpb⟩
  ihave Hd := bytesC_bytesCC _ _ $$ Hd
  ihave Hm := metaOptC_smOptCC _ _ $$ Hm
  iexists ds, pm
  iframe HD Hd HM Hm Hpb
  ipureintro; exact Hnn

theorem snapOptC_snapOptCC (p : Loc) (o : Option SnapC) :
    snapOptC (GF := GF) p o ⊢ snapOptCC p DFrac.discard o := by
  rcases o with _ | s
  · simp only [snapOptC, snapOptCC]; iintro %H; ipureintro; exact H
  · simp only [snapOptC, snapOptCC]; iapply snapRoC_ownSnapCC

theorem msgFRoC_msgPtsCC (l : Loc) (f : MsgFC) (rs : List (Loc × MsgC)) :
    msgFRoC (GF := GF) l f (rs.map Prod.fst) ⊢ msgPtsCC l DFrac.discard DFrac.discard false (.mk f rs) := by
  unfold msgFRoC msgPtsCC
  iintro ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %cs, %rsl, %Hnn,
    #HTy, #cTy, #HTo, #cTo, #HFr, #cFr, #HTe, #cTe, #HLt, #cLt, #HIx, #cIx, #HCo, #cCo, #HVo, #cVo,
    #HRj, #cRj, #HRh, #cRh, #HEs, #Hes, #Hents, #HSn, Hsn, #HCx, #Hcx, #HRs, #Hrs, #Hpb⟩
  ihave Hsn := snapOptC_snapOptCC _ _ $$ Hsn
  iexists pty, pto, pfr, pte, plt, pix, pco, pvo, prj, prh, es, els, ps, cs, rsl
  simp only [MsgC.f, MsgC.resps]
  iframe HTy cTy HTo cTo HFr cFr HTe cTe HLt cLt HIx cIx HCo cCo HVo cVo HRj cRj HRh cRh
  iframe HEs Hes Hents HSn Hsn HCx Hcx HRs Hrs Hpb
  isplitr
  · ipureintro; exact Hnn
  simp only [Bool.false_eq_true, ↓reduceIte]
  iempintro

mutual
/-- **A frozen message is the methods' owned message at `□`**, its responses too. -/
theorem msgRoC_msgOwnCC : ∀ (l : Loc) (c : MsgC),
    msgRoC (GF := GF) l c ⊢ msgOwnCC l DFrac.discard DFrac.discard false c
  | l, .mk f rs => by
    simp only [msgRoC, msgOwnCC]
    iintro ⟨H, Hrs⟩
    isplitl [H]
    · iapply msgFRoC_msgPtsCC $$ H
    · iapply respsRoC_respsOwnCC rs $$ Hrs
theorem respsRoC_respsOwnCC : ∀ (rs : List (Loc × MsgC)),
    respsRoC (GF := GF) rs ⊢ respsOwnCC DFrac.discard rs
  | [] => by simp only [respsRoC, respsOwnCC]; exact .rfl
  | (p, c) :: rs => by
    simp only [respsRoC, respsOwnCC]
    iintro ⟨H, Hrs⟩
    isplitl [H]
    · iapply msgRoC_msgOwnCC p c $$ H
    · iapply respsRoC_respsOwnCC rs $$ Hrs
end

/-- `msgPtsCC` reads only the message's own fields and its responses' pointers. -/
theorem msgPtsCC_congr (l : Loc) (dq dqe : DFrac) (cap : Bool) (c c' : MsgC) (hf : c.f = c'.f)
    (hr : c.resps.map Prod.fst = c'.resps.map Prod.fst) :
    msgPtsCC (GF := GF) l dq dqe cap c = msgPtsCC l dq dqe cap c' := by
  unfold msgPtsCC; rw [hf, hr]

/-- **`PbCodecOk`'s witness at `pbMessageC`**: the message fresh (`msgFresh`, every nested level's flag), and
`sync/atomic` initialized (a cached append's nested `PbModelSize` loads a cache atomically; `PbFreshOk`'s
append takes no package's initialization, the uncached `PbModelSize` that leaves the witness has it). -/
def msgCodecFresh (l : Loc) (c : MsgC) : IProp GF :=
  iprop(msgFresh l c ∗ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic)

instance msgCodecFresh_persistent (l : Loc) (c : MsgC) : Persistent (msgCodecFresh (GF := GF) l c) := by
  unfold msgCodecFresh; infer_instance

/-- **`PbCodecOk`'s `PbModelUnmarshal(b)` conjunct at `pbMessageC`** (the part not proved yet: see the file
header). -/
def pbMessageC_unmarshalOk : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (l : Loc),
    {{ (pbMessageC (GF := GF)).data.blank l ∗ b ↦*{dq} bs }}
      (App (Val (l @!! go.GoType.PointerType (pbMessageC (GF := GF)).data.ty @!! go!"PbModelUnmarshal")) (Val #b))
    {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
        ⌜(∃ c₀ : MsgC, (pbMessageC (GF := GF)).data.marshals ((pbMessageC (GF := GF)).data.modelOf c₀) ∧
            (pbMessageC (GF := GF)).data.ufValid c₀ ∧ bs = pbEncC (pbMessageC (GF := GF)) c₀) →
          err = GoInterface.nil⌝ ∗
        (⌜err = GoInterface.nil⌝ -∗ ∃ c : MsgC, (pbMessageC (GF := GF)).data.decC l c ∗
          ⌜(pbMessageC (GF := GF)).data.wire ((pbMessageC (GF := GF)).data.modelOf c) bs ∧
            (pbMessageC (GF := GF)).data.size c ≤ 2 * bs.length ∧ (pbMessageC (GF := GF)).data.ufValid c ∧
            ∀ c₀ : MsgC, (pbMessageC (GF := GF)).data.marshals ((pbMessageC (GF := GF)).data.modelOf c₀) →
              (pbMessageC (GF := GF)).data.ufValid c₀ → bs = pbEncC (pbMessageC (GF := GF)) c₀ → c = c₀⌝) }}

set_option maxHeartbeats 1000000 in
/-- **`PbCodecOk`'s `PbModelUnmarshal(b)` conjunct at `pbMessageC`**, from `Message.PbModelUnmarshal`'s spec
(see the file header). -/
theorem pbMessageC_unmarshalOk_of
    (wp_Unmarshal : raftpb.Message.PbModelUnmarshal.spec (GF := GF) (hG := hG)) :
    pbMessageC_unmarshalOk (GF := GF) := by
  unfold pbMessageC_unmarshalOk
  intro b bs dq l
  simp only [pbMessageC_ty, pbMessageC_blank, pbMessageC_decC, pbMessageC_modelOf, pbMessageC_wire,
    pbMessageC_size, pbMessageC_ufValid, pbMessageC_marshals, pbEncC_pbMessageC]
  wp_start_folded as ⟨Hl, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
  wp_apply (wp_Unmarshal l _ b dq bs) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
  iapply HΦ
  iframe Hb
  have hrt : ∀ c₀ : MsgC, MsgMarshals c₀.model → (∀ q ∈ c₀.levels, ufWire q.1 q.2) → bs = msgEncC c₀ →
      c₀.resps = [] ∧ msgDecodeC bs = some (.mk c₀.f []) := by
    intro c₀ hm hu he
    subst he
    exact msgDecodeC_enc_of c₀ hm hu hbl
  cases hc : msgDecodeC bs with
  | none =>
    simp only
    icases Hr with %Herr
    isplitr
    · ipureintro
      rintro ⟨c₀, hm, hu, he⟩
      rw [(hrt c₀ hm hu he).2] at hc
      cases hc
    · iintro %h
      exact absurd h Herr
  | some t =>
    simp only
    icases Hr with ⟨%Herr, %c, Hm, %Hc⟩
    obtain ⟨hcf, hcr⟩ := Hc
    isplitr
    · ipureintro; intro _; exact Herr
    iintro %_
    iexists (MsgC.mk c.f (c.resps.map fun r => (r.1, MsgC.blank)))
    isplitl [Hm]
    · rw [msgPtsCC_congr l _ _ _ (MsgC.mk c.f (c.resps.map fun r => (r.1, MsgC.blank))) c rfl
        (by simp [MsgC.resps])]
      iexact Hm
    ipureintro
    have hfl : ∀ q ∈ c.f.levels, ufWire q.1 q.2 := by
      rw [hcf]; exact msgUfOk_levels (msgDecodeC_ufOk hc)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact msgDecOk_of_decodeC hc _ (by simp only [MsgC.f]; exact hcf)
    · rw [msgSize_blankResps, hcf, hcr]
      exact msgDecodeC_size hc
    · intro q hq
      simp only [MsgC.levels, List.mem_append] at hq
      rcases hq with hq | hq
      · exact hfl q hq
      · exact blank_levels_ok _ q hq
    · intro c₀ hm hu he
      obtain ⟨hr0, hd⟩ := hrt c₀ hm hu he
      rw [hd] at hc
      cases hc
      simp only [MsgT.f_mk, MsgT.resps_mk, List.length_nil, List.length_eq_zero_iff] at hcf hcr
      rcases c₀ with ⟨f₀, rs₀⟩
      simp only [MsgC.resps] at hr0
      subst hr0
      rw [hcf, hcr]
      rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- **`raftpb.Message`'s generated methods meet `PbCodecOk`, given the decoder's conjunct** (see the file
header). -/
theorem pbMessageC_codecOk_of
    (wp_Size : raftpb.Message.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : raftpb.Message.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : raftpb.Message.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : raftpb.Message.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Clone : raftpb.Message.PbModelClone.spec (GF := GF) (hG := hG))
    (hU : pbMessageC_unmarshalOk (GF := GF)) :
    PbCodecOk (pbMessageC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  refine ⟨by simp only [pbMessageC_ty]; go_type_set, by simp only [pbMessageC_ty]; go_type_set, msgCodecFresh,
    ⟨fun l c => msgCodecFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, hU, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : MsgC) hsz
    simp only [pbMessageC_ty, pbMessageC_roC, pbMessageC_size] at hsz ⊢
    unfold msgCodecFresh
    wp_start_folded as ⟨#Hro, Hfr⟩
    icases Hfr with ⟨#Hfr, #Hat⟩
    ihave Hm := msgRoC_msgOwnCC l c $$ Hro
    wp_apply (wp_Size l DFrac.discard DFrac.discard false c true true (fun _ => rfl)) $$ [$Hat $Hm]
      as %n ⟨-, %Hn, -⟩
    · simp only [↓reduceIte]; iexact Hfr
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true), fresh: the encoding
  · intro l (c : MsgC) b bs _ hlen
    simp only [pbMessageC_ty, pbMessageC_roC, pbMessageC_size, pbEncC_pbMessageC] at hlen ⊢
    unfold msgCodecFresh
    wp_start_folded as ⟨#Hro, Hfr, Hb, Hcap⟩
    icases Hfr with ⟨#Hfr, #Hat⟩
    ihave Hm := msgRoC_msgOwnCC l c $$ Hro
    ihave #Hfr' : iprop(if true then msgFresh l c else True) $$ []
    · simp only [↓reduceIte]; iexact Hfr
    wp_apply (wp_Append l DFrac.discard DFrac.discard false c b bs true true (fun _ => rfl) (by omega))
      $$ [$Hat $Hm $Hfr' $Hb $Hcap] as %b' %err ⟨-, %Herr, Hb', Hcap', Hk⟩
    subst Herr
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the message fresh
  · intro l (c : MsgC)
    simp only [pbMessageC_ty, pbMessageC_roC, pbMessageC_size]
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    ihave Hm := msgRoC_msgOwnCC l c $$ Hro
    wp_apply (wp_Size l DFrac.discard DFrac.discard false c false false (fun h => by cases h)) $$ [$Hat $Hm]
      as %n ⟨-, %Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn
    · iintro %h
      have h' : msgSize c < 2 ^ 63 := h
      unfold msgCodecFresh
      iframe Hat
      iapply Hfr
      ipureintro
      first | exact ⟨rfl, rfl, rfl, h'⟩ | exact ⟨rfl, rfl, h'⟩ | exact ⟨rfl, h'⟩ | exact h' | simp [h']
  -- PbModelIsInit()
  · intro l (c : MsgC)
    simp only [pbMessageC_ty, pbMessageC_roC]
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : MsgC)
    simp only [pbMessageC_ty, pbMessageC_roC]
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelClone()
  · intro l (c : MsgC)
    simp only [pbMessageC_ty, pbMessageC_roC, pbMessageC_decC, pbMessageC_modelOf, pbMessageC_eqv,
      pbMessageC_ufValid, pbMessageC_marshals]
    wp_start_folded as #Hro
    ihave %Hu := msgRoC_uf l c $$ Hro
    ihave Hm := msgRoC_msgOwnCC l c $$ Hro
    ihave ⟨%Hnn, Hm⟩ := msgOwnCC_nn l _ _ _ c $$ Hm
    have hfm : (msgMergeC msgEmpty c).f = c.f := by
      rw [msgMergeC_eq]; exact msgFMerge_empty c.f
    have hrm : (msgMergeC msgEmpty c).resps.length = c.resps.length := by
      rw [msgMergeC_eq]; simp [msgEmpty, MsgT.resps]
    have hfl : ∀ q ∈ c.f.levels, ufWire q.1 q.2 := by
      intro q hq; apply Hu; rcases c with ⟨f, rs⟩; simp [MsgC.levels, MsgC.f] at hq ⊢; exact Or.inl hq
    have hu : msgUfOk (msgMergeC msgEmpty c) := by
      unfold msgUfOk
      rw [hfm]
      refine ⟨hfl (msgSchema, c.f.uf) (by simp [MsgFC.levels]),
        fun e he => hfl (entrySchema, e.uf) (by simp [MsgFC.levels]; exact Or.inr (Or.inl ⟨e, he, rfl⟩)), ?_⟩
      intro s hs
      rw [Option.mem_def] at hs
      refine ⟨hfl (snapSchema, s.uf) (by simp [MsgFC.levels, snapLevels, hs]), ?_⟩
      intro m hm
      rw [Option.mem_def] at hm
      refine ⟨hfl (metaSchema, m.uf) (by simp [MsgFC.levels, snapLevels, metaLevels, hs, hm]), ?_⟩
      intro cs hcs
      rw [Option.mem_def] at hcs
      exact hfl (csSchema, cs.uf) (by simp [MsgFC.levels, snapLevels, metaLevels, csLevels, hs, hm, hcs])
    iapply wp_fupd
    wp_apply (wp_Clone l DFrac.discard DFrac.discard false c) $$ [Hm] as %i Hi
    · iright; iexact Hm
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hst, -⟩
    subst Hi
    imod (msgDecSt_freeze l' (msgMergeC msgEmpty c) hu) $$ Hst with ⟨%c', Hown, %Hc'⟩
    imodintro
    iapply HΦ
    obtain ⟨hf', hr'⟩ := Hc'
    rw [hfm] at hf'
    iexists ((MsgC.mk c'.f (c'.resps.map fun r => (r.1, MsgC.blank)) : MsgC) : (pbMessageC (GF := GF)).data.C)
    isplitl [Hown]
    · rw [pbMessageC_decC, msgPtsCC_congr l' _ _ _ (MsgC.mk c'.f (c'.resps.map fun r => (r.1, MsgC.blank))) c' rfl
        (by simp [MsgC.resps])]
      iexact Hown
    ipureintro
    exact clone_pure c c' hf' (hr'.trans hrm) hfl

/-- **`raftpb.Message`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbMessageC_codecOk
    (wp_Size : raftpb.Message.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : raftpb.Message.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : raftpb.Message.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : raftpb.Message.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : raftpb.Message.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : raftpb.Message.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbMessageC (GF := GF)) :=
  pbMessageC_codecOk_of wp_Size wp_Append wp_IsInit wp_IsNil wp_Clone (pbMessageC_unmarshalOk_of wp_Unmarshal)

end proof

end EtcdGrove
end Perennial
