/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Message__PbModelSize.lean`, by induction over the message's
responses (a response is a smaller content: `MsgC.sizeOf_resp`), each sized by the method itself: cached,
the size cache is loaded from the message's `protobuf` invariant (`pbMsg`) and, if above 0, returned less
one; otherwise each field adds its part of `msgSize` in field-number order (`msgSizeParts`), each step
joined (`wp_join`) into the running sum claimed under the size bound (`partStep`, `loopStep`): the scalars
their tags and varints, each entry (frozen, `entRoC`) its tag, its size's varint and its size
(`Entry.PbModelSize`), the snapshot its own (`Snapshot.PbModelSize`), `Context` its tag, length and bytes,
each response its own (this method, the induction hypothesis), the unknown fields their length; every
nested call at the same `cached`, with its witness out of the caller's (`msgEntsFresh_at`, `msgSnapFresh_at`,
`respsFresh_at`) and its witness wand collected (`entsFresh_snoc`, `msgSnapFresh_mk`, `respsFresh_snoc`); the
cache is stored into the invariant, which keeps the flag's claim (`msgOwnCC_agree`: the fields at `dq` agree with
every carrier, the nested ones included) and sets it when the message is frozen (`msgOwnCC_pbCells`), and the
witness `msgFresh` is assembled (since 2026-12-03, `Message`'s real carrier).
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 8000000 in
theorem raftpb.Message.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SizeE : raftpb.Entry.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SizeS : raftpb.Snapshot.PbModelSize.spec (GF := GF) (hG := hG)) :
    raftpb.Message.PbModelSize.spec (GF := GF) (hG := hG) := by
  have key : ∀ (N : Nat) (c : MsgC), sizeOf c < N → ∀ (l : Loc) (dq dqe : DFrac) (cap cached fr : Bool),
      (cached = true → fr = true) →
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ msgOwnCC (GF := GF) l dq dqe cap c ∗
          (if fr then msgFresh l c else True) }}
        (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelSize")) (Val #cached))
      {{ (n : w64), RET #n; msgOwnCC l dq dqe cap c ∗ ⌜msgSize c < 2 ^ 63 → sint.Z n = msgSize c⌝ ∗
          (⌜cached = false ∧ dq = DFrac.discard ∧ dqe = DFrac.discard ∧ msgSize c < 2 ^ 63⌝ -∗
            msgFresh l c) }} := by
    intro N
    induction N with
    | zero => intro c hc; omega
    | succ N IH =>
    intro c hc l dq dqe cap cached fr hcf
    obtain ⟨Q, hQ⟩ : ∃ Q : Prop, Q = (cached = false ∨ fr = true) := ⟨_, rfl⟩
    have hq0 : Q := by rw [hQ]; cases cached <;> simp_all
    obtain ⟨U, hU⟩ : ∃ U : Prop, U = (cached = false) := ⟨_, rfl⟩
    rw [msgFresh_unfold l c]
    wp_start as ⟨Hm, Hfr⟩
    ihave ⟨Hm, Hrs⟩ := (msgOwnCC_unfold l dq dqe cap c).1 $$ Hm
    iunfold msgPtsCC at Hm
    icases Hm with ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %cs, %rsl,
      %Hl, HTy, #CTy, HTo, #CTo, HFr, #CFr, HTe, #CTe, HLt, #CLt, HIx, #CIx, HCo, #CCo, HVo, #CVo,
      HRj, #CRj, HRh, #CRh, HE, He, #Hents, Hcap, HS, Hs, HC, #Cc, HR, Hr, #Hpb⟩
    ihave ⟨HE, HED⟩ := ptsTo_discard_dup _ _ _ $$ HE
    ihave ⟨He, HeD⟩ := ownSlice_discard_dup _ _ _ $$ He
    ihave ⟨HS, HSD⟩ := ptsTo_discard_dup _ _ _ $$ HS
    ihave ⟨Hfr1, Hfr⟩ := if_sep fr _ _ $$ Hfr
    ihave ⟨#HfE, Hfr⟩ := if_sep fr _ _ $$ Hfr
    ihave ⟨#HfS, #HfR⟩ := if_sep fr _ _ $$ Hfr
    -- the invariant this call uses: the caller's witness's, if it holds one, else the message's own
    ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raftpb.Message l c.f.uf (msgSize c) fr $$ Hpb Hfr1
    ihave #Hpb0 := Hpb
    iunfold pbMsg at Hpb0
    icases Hpb0 with ⟨-, ⟨%us, #HU, #HUs⟩, %Huf⟩
    iunfold pbCacheInv at Hinv
    ihave %Hll := BigSepL2.bigSepL2_length $$ Hents
    ihave %Hel := ownSlice_len _ _ _ $$ He
    ihave %Hrl := ownSlice_len _ _ _ $$ Hr
    wp_auto
    simp only [decide_eq_false Hl]
    wp_auto
    wp_if_destruct
    -- cached: the size cache, from the invariant (the other goal: uncached)
    all_goals try (
      wp_apply (wp_LoadInt32 _ (DFrac.own 1))
      iinv Hinv with >Hi Hclose
      icases Hi with ⟨%st, %sc0, %o, Hst, Hsc, Ho⟩
      ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt raftpb.Message l c.f.uf γ sc0 o (msgSize c) fr $$ Ho Hset
      iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
      iintro Hclose2
      inext
      iexists sc0
      iframe Hsc
      iintro Hsc
      imod Hclose2 with -
      imod Hclose $$ [Hst Hsc Ho] with -
      · inext; iexists st, sc0, o; iframe
      imodintro
      wp_auto
      wp_if_destruct
      · iapply HΦ
        isplitl [HTy HTo HFr HTe HLt HIx HCo HVo HRj HRh HE He Hcap HS Hs HC HR Hr Hrs]
        · iapply (msgOwnCC_unfold l dq dqe cap c).2
          iframe Hrs
          iapply (msgPtsCC_fold l dq dqe cap c pty pto pfr pte plt pix pco pvo prj prh es els ps cs rsl Hl)
            $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
              HS Hs HC Cc HR Hr Hpb
        isplitr
        · ipureintro
          intro hsz
          obtain ⟨hsc, -⟩ := Hfsc (hcf rfl)
          subst hsc
          unfold cacheStore at Hif ⊢
          split
          · rename_i hgt
            simp only [hgt, ↓reduceIte] at Hif
            exact absurd Hif (by simp)
          · rename_i hle
            simp only [hle, ↓reduceIte] at Hif
            word
        · iintro %h; cases h.1)
    all_goals try iclear Hset
    all_goals have Hn0 : Q → msgSize c < 2 ^ 63 →
        sint.Z (W64 0) = (((msgSizeParts c).take 0).sum : Int) := fun _ _ => by simp
    -- `Type` (part 0)
    all_goals
      wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HTy" ∷ l.[raftpb.Message, go!"Type"] ↦{dq} pty ∗
          "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 1).sum : Int)⌝)
        at next with [n m HTy] as ⟨%nv1, n, m, HTy, %Hn1⟩
      · rcases ho : c.f.type with _ | v
        · ihave #Hc := CTy
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 0 _ rfl Q _ _ Hn0 (fun _ => by rw [ho]; exact stepNone _)
        · ihave #Hc := CTy
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_apply wp_SizeVarint
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 0 _ rfl Q _ _ Hn0 (fun _ => by rw [ho]; exact stepEnum _ v)
    -- `To` (part 1)
    all_goals
      wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HTo" ∷ l.[raftpb.Message, go!"To"] ↦{dq} pto ∗
          "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 2).sum : Int)⌝)
        at next with [n m HTo] as ⟨%nv2, n, m, HTo, %Hn2⟩
      · rcases ho : c.f.to with _ | v
        · ihave #Hc := CTo
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 1 _ rfl Q _ _ Hn1 (fun _ => by rw [ho]; exact stepNone _)
        · ihave #Hc := CTo
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_apply wp_SizeVarint
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 1 _ rfl Q _ _ Hn1 (fun _ => by rw [ho]; exact stepW64 _ v)
    -- `From` (part 2)
    all_goals
      wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HFr" ∷ l.[raftpb.Message, go!"From"] ↦{dq} pfr ∗
          "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 3).sum : Int)⌝)
        at next with [n m HFr] as ⟨%nv3, n, m, HFr, %Hn3⟩
      · rcases ho : c.f.frm with _ | v
        · ihave #Hc := CFr
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 2 _ rfl Q _ _ Hn2 (fun _ => by rw [ho]; exact stepNone _)
        · ihave #Hc := CFr
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_apply wp_SizeVarint
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 2 _ rfl Q _ _ Hn2 (fun _ => by rw [ho]; exact stepW64 _ v)
    -- `Term` (part 3)
    all_goals
      wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HTe" ∷ l.[raftpb.Message, go!"Term"] ↦{dq} pte ∗
          "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 4).sum : Int)⌝)
        at next with [n m HTe] as ⟨%nv4, n, m, HTe, %Hn4⟩
      · rcases ho : c.f.term with _ | v
        · ihave #Hc := CTe
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 3 _ rfl Q _ _ Hn3 (fun _ => by rw [ho]; exact stepNone _)
        · ihave #Hc := CTe
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_apply wp_SizeVarint
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 3 _ rfl Q _ _ Hn3 (fun _ => by rw [ho]; exact stepW64 _ v)
    -- `LogTerm` (part 4)
    all_goals
      wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HLt" ∷ l.[raftpb.Message, go!"LogTerm"] ↦{dq} plt ∗
          "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 5).sum : Int)⌝)
        at next with [n m HLt] as ⟨%nv5, n, m, HLt, %Hn5⟩
      · rcases ho : c.f.logTerm with _ | v
        · ihave #Hc := CLt
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 4 _ rfl Q _ _ Hn4 (fun _ => by rw [ho]; exact stepNone _)
        · ihave #Hc := CLt
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_apply wp_SizeVarint
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 4 _ rfl Q _ _ Hn4 (fun _ => by rw [ho]; exact stepW64 _ v)
    -- `Index` (part 5)
    all_goals
      wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HIx" ∷ l.[raftpb.Message, go!"Index"] ↦{dq} pix ∗
          "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 6).sum : Int)⌝)
        at next with [n m HIx] as ⟨%nv6, n, m, HIx, %Hn6⟩
      · rcases ho : c.f.index with _ | v
        · ihave #Hc := CIx
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 5 _ rfl Q _ _ Hn5 (fun _ => by rw [ho]; exact stepNone _)
        · ihave #Hc := CIx
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_apply wp_SizeVarint
          wp_join_done
          iexists _
          iframe
          ipureintro
          exact partStep c 5 _ rfl Q _ _ Hn5 (fun _ => by rw [ho]; exact stepW64 _ v)
    -- the entries (part 6)
    all_goals
      ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
          "e" ∷ e_ptr ↦ ev ∗ "He" ∷ es ↦*{dqe} els ∗ "%Hj" ∷ ⌜j ≤ c.f.entries.length⌝ ∗
          "HEW" ∷ (⌜U ∧ msgSize c < 2 ^ 63⌝ -∗
            [∗list] p;e ∈ els.take j;c.f.entries.take j, entFresh p e) ∗
          "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = ((((msgSizeParts c).take 6).sum +
            ((c.f.entries.map fun e => lenSize (entrySize e)).take j).sum : Nat) : Int)⌝ : IProp GF)
          $$ [i n e He]
      · iexists 0, _, _
        iframe
        isplitr
        · ipureintro; omega
        isplitr
        · iintro _
          simp only [List.take_zero]
          iapply (BigSepL2.bigSepL2_nil (Φ := fun _ a b => entFresh (GF := GF) a b)).2
          iempintro
        ipureintro
        exact loopStart c 6 _ Q _ Hn6
      wp_for HI
      by_cases hj : j < c.f.entries.length
      · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j es.len Hel.2 (by omega)
        simp only [decide_eq_true hc, ↓reduceIte]
        try simp only [_root_.decide_true, ↓reduceIte]
        wp_auto
        simp only [h0, hc, _root_.and_self, ↓reduceIte]
        obtain ⟨x, hx⟩ : ∃ x, els[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨en, hen⟩ : ∃ en, c.f.entries[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
        ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => entRoC (GF := GF) a b) hx hen $$ Hents
        wp_apply (wp_load_slice_index (V := Loc) es (sint.Z (W64 (j : Int))) els dqe x h0) $$ [He] as He
        · iframe; ipureintro; rw [hsj]; exact hx
        try wp_auto
        ihave ⟨HE, He, Hxw⟩ := msgEntsFresh_at l dq dqe es els c.f.entries j x en hx hen fr $$ HE He HfE
        wp_apply (wp_SizeE x en _ fr) $$ [$Hx $Hxw] as %k ⟨%Hk, Hkw⟩
        ihave HEW := entsFresh_snoc _ _ (by
            intro h; obtain ⟨h1, h2⟩ := h; subst hU; have h3 := entrySize_lt c j en hen h2
            first | exact h3 | exact ⟨h1, h3⟩ | exact absurd h1 (by decide) | simp_all)
          els c.f.entries j x en hx hen $$ HEW Hkw
        try wp_auto
        wp_apply wp_SizeVarint
        try wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, x
        rw [hw]
        iframe
        ipureintro
        refine ⟨hj, ?_⟩
        exact loopStep c 6 _ rfl j _ (by simp [hen]) Q nv _ Hn
          (fun hq => stepSub nv k (entrySize en) (Hk (by subst hQ; exact hq)))
      · have hc := rangeIdx_end j es.len Hel.2 (by omega) (by omega)
        simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
        have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
        try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
        have Hn7 := loopEnd c 6 _ rfl j (by simp; omega) Q nv Hn
        have hje : j = c.f.entries.length := by omega
        subst hje
        rw [List.take_length, List.take_of_length_le (show els.length ≤ c.f.entries.length by omega)]
        clear Hn hj hc
        try wp_auto
        -- `Commit` (part 7)
        all_goals
          wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HCo" ∷ l.[raftpb.Message, go!"Commit"] ↦{dq} pco ∗
              "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 8).sum : Int)⌝)
            at next with [n m HCo] as ⟨%nv8, n, m, HCo, %Hn8⟩
          · rcases ho : c.f.commit with _ | v
            · ihave #Hc := CCo
              iunfold optCell at Hc
              try simp only
              icases Hc with %Hp; subst Hp
              wp_auto
              wp_join_done
              iexists _
              iframe
              ipureintro
              exact partStep c 7 _ rfl Q _ _ Hn7 (fun _ => by rw [ho]; exact stepNone _)
            · ihave #Hc := CCo
              iunfold optCell at Hc
              try simp only
              ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
              try wp_auto
              simp only [decide_eq_false Hp, Bool.not_false]
              wp_auto
              wp_apply wp_SizeVarint
              wp_join_done
              iexists _
              iframe
              ipureintro
              exact partStep c 7 _ rfl Q _ _ Hn7 (fun _ => by rw [ho]; exact stepW64 _ v)
        -- the snapshot (part 8)
        all_goals
          wp_join iprop(∃ (nv : w64) (cb : Bool), "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗
              "cached" ∷ cached_ptr ↦ cb ∗ "%Hcb" ∷ ⌜(cb = true → fr = true) ∧ (U → cb = false)⌝ ∗
              "HS" ∷ l.[raftpb.Message, go!"Snapshot"] ↦{dq} ps ∗
              "Hs" ∷ snapOptCC ps dq c.f.snapshot ∗
              "HSW" ∷ (⌜U ∧ dq = DFrac.discard ∧ msgSize c < 2 ^ 63⌝ -∗ msgSnapFresh l c.f.snapshot) ∗
              "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 9).sum : Int)⌝)
            at next with [n m cached HS Hs HSD] as ⟨%nv9, %cb, n, m, cached, %Hcb, HS, Hs, HSW, %Hn9⟩
          · rcases ho : c.f.snapshot with _ | s
            · iunfold snapOptCC at Hs
              icases Hs with %Hp; subst Hp
              wp_auto
              wp_join_done
              iexists _, _
              iframe
              isplitr
              · ipureintro
                refine ⟨by first | exact hcf | (intro h; cases h), by subst hU; exact fun h => h⟩
              isplitr
              · iunfold snapOptCC; ipureintro; rfl
              isplitr
              · iintro _; iapply (msgSnapFresh_none l none rfl)
              ipureintro
              exact partStep c 8 _ rfl Q _ _ Hn8 (fun _ => by rw [ho]; exact stepNone _)
            · iunfold snapOptCC at Hs
              ihave %Hp := ownSnapCC_nn _ _ _ $$ Hs
              try wp_auto
              simp only [decide_eq_false Hp, Bool.not_false]
              wp_auto
              ihave ⟨HS, Hsw⟩ := msgSnapFresh_at l ps dq (some s) s rfl fr $$ HS HfS
              first
                | wp_apply (wp_SizeS ps dq s false fr (fun h => by cases h)) $$ [$Hs $Hsw] as %k ⟨Hs, %Hk, Hkw⟩
                | wp_apply (wp_SizeS ps dq s true fr hcf) $$ [$Hs $Hsw] as %k ⟨Hs, %Hk, Hkw⟩
              ihave HSW := msgSnapFresh_mk l ps dq (some s) s rfl (U ∧ dq = DFrac.discard ∧ msgSize c < 2 ^ 63) _
                (by
                  intro h; obtain ⟨h1, h2, h3⟩ := h; subst hU; have h4 := snapSize_lt c s ho h3
                  refine ⟨h2, ?_⟩
                  first | exact ⟨h1, h2, h4⟩ | exact ⟨h2, h4⟩ | exact h4 | exact absurd h1 (by decide) | simp_all)
                $$ HSD Hkw
              try wp_auto
              wp_apply wp_SizeVarint
              try wp_auto
              wp_join_done
              iexists _, _
              iframe
              isplitr
              · ipureintro
                refine ⟨by first | exact hcf | (intro h; cases h), by subst hU; exact fun h => h⟩
              isplitl [Hs]
              · iunfold snapOptCC; iexact Hs
              ipureintro
              exact partStep c 8 _ rfl Q _ _ Hn8
                (fun hq => by rw [ho]; exact stepSub _ k _ Hk)
        -- `Reject` (part 9)
        all_goals
          wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HRj" ∷ l.[raftpb.Message, go!"Reject"] ↦{dq} prj ∗
              "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 10).sum : Int)⌝)
            at next with [n m HRj] as ⟨%nv10, n, m, HRj, %Hn10⟩
          · rcases ho : c.f.reject with _ | v
            · ihave #Hc := CRj
              iunfold optCell at Hc
              try simp only
              icases Hc with %Hp; subst Hp
              wp_auto
              wp_join_done
              iexists _
              iframe
              ipureintro
              exact partStep c 9 _ rfl Q _ _ Hn9 (fun _ => by rw [ho]; exact stepNone _)
            · ihave #Hc := CRj
              iunfold optCell at Hc
              try simp only
              ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
              try wp_auto
              simp only [decide_eq_false Hp, Bool.not_false]
              wp_auto
              wp_apply wp_EncodeBool
              wp_apply wp_SizeVarint
              wp_join_done
              iexists _
              iframe
              ipureintro
              exact partStep c 9 _ rfl Q _ _ Hn9 (fun _ => by rw [ho]; exact stepBool _ v)
        -- `RejectHint` (part 10)
        all_goals
          wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HRh" ∷ l.[raftpb.Message, go!"RejectHint"] ↦{dq} prh ∗
              "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 11).sum : Int)⌝)
            at next with [n m HRh] as ⟨%nv11, n, m, HRh, %Hn11⟩
          · rcases ho : c.f.rejectHint with _ | v
            · ihave #Hc := CRh
              iunfold optCell at Hc
              try simp only
              icases Hc with %Hp; subst Hp
              wp_auto
              wp_join_done
              iexists _
              iframe
              ipureintro
              exact partStep c 10 _ rfl Q _ _ Hn10 (fun _ => by rw [ho]; exact stepNone _)
            · ihave #Hc := CRh
              iunfold optCell at Hc
              try simp only
              ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
              try wp_auto
              simp only [decide_eq_false Hp, Bool.not_false]
              wp_auto
              wp_apply wp_SizeVarint
              wp_join_done
              iexists _
              iframe
              ipureintro
              exact partStep c 10 _ rfl Q _ _ Hn10 (fun _ => by rw [ho]; exact stepW64 _ v)
        -- `Context` (part 11)
        all_goals
          wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HC" ∷ l.[raftpb.Message, go!"Context"] ↦{dq} cs ∗
              "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 12).sum : Int)⌝)
            at next with [n m HC] as ⟨%nv12, n, m, HC, %Hn12⟩
          · rcases ho : c.f.context with _ | d
            · ihave #Hc := Cc
              iunfold bytesC at Hc
              icases Hc with %Hp; subst Hp
              wp_auto
              wp_join_done
              iexists _
              iframe
              ipureintro
              exact partStep c 11 _ rfl Q _ _ Hn11 (fun _ => by rw [ho]; exact stepNone _)
            · ihave #Hc := Cc
              iunfold bytesC at Hc
              icases Hc with ⟨%Hp, #Hd⟩
              ihave %Hdl := ownSlice_len _ _ _ $$ Hd
              try wp_auto
              simp only [Hp, _root_.decide_false, Bool.not_false]
              wp_auto
              wp_apply wp_SizeVarint
              try wp_auto
              wp_join_done
              iexists _
              iframe
              ipureintro
              exact partStep c 11 _ rfl Q _ _ Hn11
                (fun _ => by rw [ho]; exact stepBytes _ cs.len d (models_lab.pbcodec.uintOfSint _ _ Hdl))
        -- `Vote` (part 12)
        all_goals
          wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HVo" ∷ l.[raftpb.Message, go!"Vote"] ↦{dq} pvo ∗
              "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 13).sum : Int)⌝)
            at next with [n m HVo] as ⟨%nv13, n, m, HVo, %Hn13⟩
          · rcases ho : c.f.vote with _ | v
            · ihave #Hc := CVo
              iunfold optCell at Hc
              try simp only
              icases Hc with %Hp; subst Hp
              wp_auto
              wp_join_done
              iexists _
              iframe
              ipureintro
              exact partStep c 12 _ rfl Q _ _ Hn12 (fun _ => by rw [ho]; exact stepNone _)
            · ihave #Hc := CVo
              iunfold optCell at Hc
              try simp only
              ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
              try wp_auto
              simp only [decide_eq_false Hp, Bool.not_false]
              wp_auto
              wp_apply wp_SizeVarint
              wp_join_done
              iexists _
              iframe
              ipureintro
              exact partStep c 12 _ rfl Q _ _ Hn12 (fun _ => by rw [ho]; exact stepW64 _ v)
        -- the responses (part 13), each by this method (the induction hypothesis)
        all_goals
          ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
              "e" ∷ e_ptr ↦ ev ∗ "Hr" ∷ rsl ↦*{dq} c.resps.map Prod.fst ∗ "Hrs" ∷ respsOwnCC dq c.resps ∗
              "%Hj" ∷ ⌜j ≤ c.resps.length⌝ ∗
              "HRW" ∷ (⌜U ∧ dq = DFrac.discard ∧ msgSize c < 2 ^ 63⌝ -∗ respsFresh (c.resps.take j)) ∗
              "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = ((((msgSizeParts c).take 13).sum +
                ((c.resps.map fun r => lenSize (msgSize r.2)).take j).sum : Nat) : Int)⌝ : IProp GF)
              $$ [i n e Hr Hrs]
          · iexists 0, _, _
            iframe
            isplitr
            · ipureintro; omega
            isplitr
            · iintro _; simp only [List.take_zero, respsFresh]; itrivial
            ipureintro
            exact loopStart c 13 _ Q _ Hn13
          wp_for HI
          by_cases hj : j < c.resps.length
          · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j rsl.len Hrl.2 (by simp at Hrl; omega)
            simp only [decide_eq_true hc, ↓reduceIte]
            try simp only [_root_.decide_true, ↓reduceIte]
            wp_auto
            simp only [h0, hc, _root_.and_self, ↓reduceIte]
            obtain ⟨⟨p, r⟩, hpr⟩ : ∃ pr, c.resps[j]? = some pr := ⟨_, List.getElem?_eq_getElem hj⟩
            have hx : (c.resps.map Prod.fst)[j]? = some p := by simp [hpr]
            ihave ⟨Hx, Hback⟩ := respsOwnCC_acc dq c.resps j p r hpr $$ Hrs
            wp_apply (wp_load_slice_index (V := Loc) rsl (sint.Z (W64 (j : Int))) _ dq p h0) $$ [Hr] as Hr
            · iframe; ipureintro; rw [hsj]; exact hx
            try wp_auto
            ihave #Hxw := respsFresh_at c.resps j p r hpr fr $$ HfR
            wp_apply (IH r (by have := MsgC.sizeOf_resp' hpr; omega) p dq dq false cb fr Hcb.1) $$ [$Hx $Hxw]
              as %k ⟨Hx, %Hk, Hkw⟩
            ihave HRW := respsFresh_snoc _ _
              (fun h => ⟨Hcb.2 h.1, h.2.1, h.2.1, respSize_lt c j p r hpr h.2.2⟩) c.resps j p r hpr $$ HRW Hkw
            ihave Hrs := Hback $$ Hx
            try wp_auto
            wp_apply wp_SizeVarint
            try wp_auto
            wp_for_post
            iframe
            iexists (j + 1), _, p
            rw [hw]
            iframe
            ipureintro
            refine ⟨hj, ?_⟩
            exact loopStep c 13 _ rfl j _ (by simp [hpr]) Q nv _ Hn
              (fun hq => stepSub nv k (msgSize r) Hk)
          · have hc := rangeIdx_end j rsl.len Hrl.2 (by simp at Hrl; omega) (by simp at Hrl; omega)
            simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
            have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
            try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
            have Hn14 := loopEnd c 13 _ rfl j (by simp; omega) Q nv Hn
            have hje : j = c.resps.length := by omega
            subst hje
            rw [List.take_length]
            clear Hn hj hc
            try wp_auto
            ihave %Hul := ownSlice_len _ _ _ $$ HUs
            -- the cache stored (into the invariant, which keeps the flag's claim, and sets it when the
            -- message is frozen), the size returned, and the witness assembled
            wp_if_destruct
            all_goals
              first
                | obtain ⟨M, hM⟩ := w64_name_lt Hif
                | obtain ⟨M, hM⟩ := w64_name_nlt Hif
              have keyM : msgSize c < 2 ^ 63 → sint.Z M = msgSize c := by
                intro hb
                subst hM
                have := partStep c 14 _ rfl Q nv _ Hn14 (fun _ => stepUf nv c.f.uf) hq0 hb
                rw [partAll] at this
                rw [models_lab.pbcodec.w64OfNat us.len c.f.uf.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
                exact this
              rw [← hM] at Hif ⊢
              ihave HM : msgOwnCC l dq dqe cap c $$ [HTy HTo HFr HTe HLt HIx HCo HVo HRj HRh HE He Hcap HS Hs HC HR Hr Hrs]
              · iapply (msgOwnCC_unfold l dq dqe cap c).2
                iframe Hrs
                iapply (msgPtsCC_fold l dq dqe cap c pty pto pfr pte plt pix pco pvo prj prh es els ps cs rsl Hl)
                  $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
                    HS Hs HC Cc HR Hr Hpb
              wp_apply (wp_StoreInt32 _ _)
              iinv Hinv with >Hi Hclose
              try (exact CoPset.subseteq_top)
              icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Hg⟩
              iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
              iintro Hclose2
              inext
              iexists sc'
              iframe Hsc
              iintro Hsc
              imod Hclose2 with -
              imod pbCacheSt_store raftpb.Message l _ γ sc' o' _ _
                  (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
                    (keyM hsz))
                  _ (msgOwnCC_agree l dq dqe cap c) (dq = DFrac.discard ∧ dqe = DFrac.discard)
                  (fun h => by obtain ⟨h1, h2⟩ := h; subst h1 h2; exact msgOwnCC_pbCells l cap c)
                  $$ Hg HM with ⟨⟨%o'', Hg⟩, HM, Hrf⟩
              imod Hclose $$ [Hst Hsc Hg] with -
              · inext; iexists st', _, o''; iframe
              imodintro
              wp_auto
              iapply HΦ
              iframe HM
              isplitr
              · ipureintro; exact keyM
              · iintro %h
                first
                  | exact absurd h.1 (by decide)
                  | (have hu : U := by subst hU; rfl
                     isplitl [Hrf]
                     · unfold pbFresh pbCacheInv
                       iexists γ
                       iframe Hinv
                       iapply Hrf
                       ipureintro; exact ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩
                     isplitl [HEW HED HeD]
                     · unfold msgEntsFresh
                       iexists es, els
                       isplitl [HED]
                       · iapply HED; ipureintro; exact h.2.1
                       isplitl [HeD]
                       · iapply HeD; ipureintro; exact h.2.2.1
                       iapply HEW; ipureintro; exact ⟨hu, h.2.2.2⟩
                     isplitl [HSW]
                     · iapply HSW; ipureintro; exact ⟨hu, h.2.1, h.2.2.2⟩
                     · iapply HRW; ipureintro; exact ⟨hu, h.2.1, h.2.2.2⟩)

  intro l dq dqe cap c cached fr hcf
  exact key _ c (Nat.lt_succ_self _) l dq dqe cap cached fr hcf

end proof

end EtcdGrove
end Perennial
