/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Message__PbModelSize.lean`, by induction over the message's
responses (a response is a smaller content: `MsgC.sizeOf_resp`), each sized by the method itself: cached,
the size cache is loaded from the message's `protobuf` invariant (`pbMsg`) and, if above 0, returned less
one; otherwise each field adds its part of `msgSize` in field-number order (`msgSizeParts`), each step
joined (`wp_join`) into the running sum claimed under the size bound (`partStep`, `loopStep`): the scalars
their tags and varints, each entry (frozen, `entRoC`) its tag, its size's varint and its size
(`Entry.PbModelSize`), the snapshot its own (`Snapshot.PbModelSize`), `Context` its tag, length and bytes,
each response its own (this method, the induction hypothesis), the unknown fields their length; the cache
is stored into the invariant (`Message`'s carrier is `False`: `pbCacheSt_false_any`).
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
  have key : ∀ (N : Nat) (c : MsgC), sizeOf c < N → ∀ (l : Loc) (dq dqe : DFrac) (cap cached : Bool),
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ msgOwnCC (GF := GF) l dq dqe cap c }}
        (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelSize")) (Val #cached))
      {{ (n : w64), RET #n; msgOwnCC l dq dqe cap c ∗
          ⌜cached = false → msgSize c < 2 ^ 63 → sint.Z n = msgSize c⌝ }} := by
    intro N
    induction N with
    | zero => intro c hc; omega
    | succ N IH =>
    intro c hc l dq dqe cap cached
    obtain ⟨Q, hQ⟩ : ∃ Q : Prop, Q = (cached = false) := ⟨_, rfl⟩
    rw [← hQ]
    wp_start as Hm
    ihave ⟨Hm, Hrs⟩ := (msgOwnCC_unfold l dq dqe cap c).1 $$ Hm
    iunfold msgPtsCC at Hm
    icases Hm with ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %cs, %rsl,
      %Hl, HTy, #CTy, HTo, #CTo, HFr, #CFr, HTe, #CTe, HLt, #CLt, HIx, #CIx, HCo, #CCo, HVo, #CVo,
      HRj, #CRj, HRh, #CRh, HE, He, #Hents, Hcap, HS, Hs, HC, #Cc, HR, Hr, #Hpb⟩
    ihave #Hpb0 := Hpb
    iunfold pbMsg at Hpb0
    icases Hpb0 with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, %Huf⟩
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
        isplitl
        · iapply (msgOwnCC_unfold l dq dqe cap c).2
          iframe Hrs
          iapply (msgPtsCC_fold l dq dqe cap c pty pto pfr pte plt pix pco pvo prj prh es els ps cs rsl Hl)
            $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
              HS Hs HC Cc HR Hr Hpb
        ipureintro; intro h; subst hQ; cases h)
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
          "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = ((((msgSizeParts c).take 6).sum +
            ((c.f.entries.map fun e => lenSize (entrySize e)).take j).sum : Nat) : Int)⌝ : IProp GF)
          $$ [i n e He]
      · iexists 0, _, _
        iframe
        ipureintro
        exact ⟨by omega, loopStart c 6 _ Q _ Hn6⟩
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
        wp_apply (wp_SizeE x en _ false) $$ [$Hx] as %k ⟨%Hk, -⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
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
          (fun hq => stepSub nv k (entrySize en) (Hk (Or.inl (by subst hQ; exact hq))))
      · have hc := rangeIdx_end j es.len Hel.2 (by omega) (by omega)
        simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
        have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
        try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
        have Hn7 := loopEnd c 6 _ rfl j (by simp; omega) Q nv Hn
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
              "cached" ∷ cached_ptr ↦ cb ∗ "%Hcb" ∷ ⌜Q → cb = false⌝ ∗
              "HS" ∷ l.[raftpb.Message, go!"Snapshot"] ↦{dq} ps ∗
              "Hs" ∷ snapOptCC ps dq c.f.snapshot ∗
              "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = (((msgSizeParts c).take 9).sum : Int)⌝)
            at next with [n m cached HS Hs] as ⟨%nv9, %cb, n, m, cached, %Hcb, HS, Hs, %Hn9⟩
          · rcases ho : c.f.snapshot with _ | s
            · iunfold snapOptCC at Hs
              icases Hs with %Hp; subst Hp
              wp_auto
              wp_join_done
              iexists _, _
              iframe
              isplitr
              · ipureintro; intro hq; subst hQ; exact hq
              isplitr
              · iunfold snapOptCC; ipureintro; rfl
              ipureintro
              exact partStep c 8 _ rfl Q _ _ Hn8 (fun _ => by rw [ho]; exact stepNone _)
            · iunfold snapOptCC at Hs
              ihave %Hp := ownSnapCC_nn _ _ _ $$ Hs
              try wp_auto
              simp only [decide_eq_false Hp, Bool.not_false]
              wp_auto
              wp_apply (wp_SizeS ps dq s _) $$ [$Hs] as %k ⟨Hs, %Hk⟩
              try wp_auto
              wp_apply wp_SizeVarint
              try wp_auto
              wp_join_done
              iexists _, _
              iframe
              isplitr
              · ipureintro; intro hq; subst hQ; exact hq
              isplitl [Hs]
              · iunfold snapOptCC; iexact Hs
              ipureintro
              exact partStep c 8 _ rfl Q _ _ Hn8
                (fun hq => by rw [ho]; exact stepSub _ k _ (Hk (by subst hQ; exact hq)))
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
              "%Hn" ∷ ⌜Q → msgSize c < 2 ^ 63 → sint.Z nv = ((((msgSizeParts c).take 13).sum +
                ((c.resps.map fun r => lenSize (msgSize r.2)).take j).sum : Nat) : Int)⌝ : IProp GF)
              $$ [i n e Hr Hrs]
          · iexists 0, _, _
            iframe
            ipureintro
            exact ⟨by omega, loopStart c 13 _ Q _ Hn13⟩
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
            wp_apply (IH r (by have := MsgC.sizeOf_resp' hpr; omega) p dq dq false _) $$ [$Hx] as %k ⟨Hx, %Hk⟩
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
              (fun hq => stepSub nv k (msgSize r) (Hk (Hcb hq)))
          · have hc := rangeIdx_end j rsl.len Hrl.2 (by simp at Hrl; omega) (by simp at Hrl; omega)
            simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
            have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
            try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
            have Hn14 := loopEnd c 13 _ rfl j (by simp; omega) Q nv Hn
            clear Hn hj hc
            try wp_auto
            ihave %Hul := ownSlice_len _ _ _ $$ HUs
            -- the cache stored (into the invariant), the size returned
            wp_if_destruct
            all_goals
              wp_apply (wp_StoreInt32 _ _)
              iinv Hinv with >Hi Hclose
              try (exact CoPset.subseteq_top)
              icases Hi with ⟨%st, %sc1, %o, Hst, Hsc, Ho⟩
              iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
              iintro Hclose2
              inext
              iexists sc1
              iframe Hsc
              iintro Hsc
              imod Hclose2 with -
              imod Hclose $$ [Hst Hsc Ho] with -
              · inext; iexists st, _, o; iframe Hst Hsc
                iapply pbCacheSt_false_any _ (fun _ _ _ => .rfl); iexact Ho
              imodintro
              wp_auto
              iapply HΦ
              isplitl
              · iapply (msgOwnCC_unfold l dq dqe cap c).2
                iframe Hrs
                iapply (msgPtsCC_fold l dq dqe cap c pty pto pfr pte plt pix pco pvo prj prh es els ps cs rsl Hl)
                  $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
                    HS Hs HC Cc HR Hr Hpb
              ipureintro
              intro hq hb
              have := partStep c 14 _ rfl Q nv _ Hn14 (fun _ => stepUf nv c.f.uf) hq hb
              rw [partAll] at this
              rw [models_lab.pbcodec.w64OfNat us.len c.f.uf.length (models_lab.pbcodec.uintOfSint _ _ Hul)]
              exact this

  intro l dq dqe cap c cached
  exact key _ c (Nat.lt_succ_self _) l dq dqe cap cached

end proof

end EtcdGrove
end Perennial
