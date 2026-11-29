-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__hasUnappliedConfChanges.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/proof_raft__hasUnappliedConfChanges.v.
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__hasUnappliedConfChanges
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__scan
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Entry__GetType
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Entry__GetIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__lastIndex

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option hygiene false in
/-- Rocq's local `read_field`: one read of `r.raftLog.f` -- the struct gives the log's
location, the log (taken out and put back around the one load) the field, whose value
the log's state pins for `applied`/`committed`. Works on `Hphys`. -/
local macro "read_field" : tactic => `(tactic| (
  wp_bind (App (Val (GoInstruction (GoLoad (go.GoType.PointerType raftLog.ty)))) (Val _))
  iapply Perennial.EtcdGrove.raft.wp_load_raftLogC $$ Hphys
  inext
  iintro Hphys
  icases Perennial.EtcdGrove.ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hback⟩
  icases Perennial.EtcdGrove.ownRaftLog_struct _ _ $$ Hlog with ⟨%lv, Hl, %Hlv, Hlb⟩
  wp_auto
  ihave Hlog := Hlb $$ Hl
  ihave Hphys := Hback $$ Hlog
  try rw [Hlv.1]
  try rw [Hlv.2]
  try clear Hlv lv))

/-! ### The pure facts of the scan -/

/-- The callback's state over the entries `xs` it has seen, with `first ↦ f`: at most one
conf-change entry, and when there is one, `f` is its index (the first one's, at position `k`). -/
private def FirstOk (xs : List EntryM) (f : w64) : Prop :=
  xs.countP (fun e => decide (IsConfEnt e)) ≤ 1 ∧
  (xs.countP (fun e => decide (IsConfEnt e)) = 1 →
    ∃ (k : Nat) (e : EntryM), xs[k]? = some e ∧ IsConfEnt e ∧
      (xs.take k).countP (fun e => decide (IsConfEnt e)) = 0 ∧ f = e.Index')

private theorem FirstOk_nil (f : w64) : FirstOk [] f := by
  simp [FirstOk]

private theorem FirstOk_nonconf {xs : List EntryM} {f : w64} {e : EntryM}
    (H : FirstOk xs f) (He : ¬ IsConfEnt e) : FirstOk (xs ++ [e]) f := by
  have Hc : (xs ++ [e]).countP (fun e => decide (IsConfEnt e)) =
      xs.countP (fun e => decide (IsConfEnt e)) := by
    simp [List.countP_append, He]
  refine ⟨Hc ▸ H.1, fun h1 => ?_⟩
  obtain ⟨k, e', Hk, Hc', Hpre, rfl⟩ := H.2 (Hc ▸ h1)
  have Hlt : k < xs.length := (List.getElem?_eq_some_iff.1 Hk).1
  refine ⟨k, e', ?_, Hc', ?_, rfl⟩
  · rw [List.getElem?_append_left Hlt]; exact Hk
  · rw [List.take_append_of_le_length (Nat.le_of_lt Hlt)]; exact Hpre

private theorem FirstOk_conf0 {xs : List EntryM} {e : EntryM}
    (H0 : xs.countP (fun e => decide (IsConfEnt e)) = 0) (He : IsConfEnt e) :
    FirstOk (xs ++ [e]) e.Index' := by
  have Hc : (xs ++ [e]).countP (fun e => decide (IsConfEnt e)) = 1 := by
    simp [List.countP_append, He, H0]
  exact ⟨Nat.le_of_eq Hc, fun _ => ⟨xs.length, e, by simp, He, by simp [H0], rfl⟩⟩

/-- The entries past `applied` are numbered from `applied + 1` on. -/
private theorem unappliedLogEnts_index {ls : LogState}
    (Hidx : LogIndicesOk ls.prev (ls.sents ++ ls.uents))
    (Hpa : uint.Z ls.prev.index' ≤ uint.Z ls.applied)
    (Hnw : uint.Z ls.applied + 1 < 2^64)
    {k : Nat} {e : EntryM} (Hk : (unappliedLogEnts ls)[k]? = some e) :
    uint.Z e.Index' = uint.Z ls.applied + 1 + k := by
  unfold unappliedLogEnts plogFrom at Hk
  rw [List.getElem?_drop] at Hk
  have Hi := Hidx _ _ Hk
  have Ha : uint.Z (ls.applied + W64 1) = uint.Z ls.applied + 1 := by word
  rw [Hi, Ha]
  push_cast
  omega

/-- The scan's range `[applied+1, lastIndex+1)` is `unappliedLogEnts`. -/
private theorem scanRange_all {ls : LogState} {i : w64}
    (Hi : uint.Z i = uint.Z ls.prev.index' + (ls.sents.length : Int) + (ls.uents.length : Int))
    (Hpa : uint.Z ls.prev.index' ≤ uint.Z ls.applied) (Hal : uint.Z ls.applied ≤ uint.Z i)
    (Hnw : uint.Z i + 1 < 2^64) :
    scanRange ls (ls.applied + W64 1) (i + W64 1) = unappliedLogEnts ls := by
  unfold scanRange unappliedLogEnts plogFrom
  apply List.take_of_length_le
  rw [List.length_drop, List.length_append]
  have Ha : uint.Z (ls.applied + W64 1) = uint.Z ls.applied + 1 := by word
  have Hi1 : uint.Z (i + W64 1) = uint.Z i + 1 := by word
  rw [Ha, Hi1]
  omega

/-- No conf-change entry past `applied`: the answer is `false`. -/
private theorem noConf_answer {ls : LogState}
    (H0 : (unappliedLogEnts ls).countP (fun e => decide (IsConfEnt e)) = 0) :
    ¬ ConfUnapplied ls := by
  rintro (⟨e, He, Hc⟩ | H2)
  · have Hm : e ∈ unappliedLogEnts ls :=
      List.mem_of_mem_take (show e ∈ (unappliedLogEnts ls).take _ from He)
    rw [List.countP_eq_zero] at H0
    exact H0 e Hm (by simpa using Hc)
  · omega

/-- One conf-change entry past `applied`, at index `f`: the answer is `f ≤ committed`. -/
private theorem oneConf_answer {ls : LogState} {f : w64}
    (Hidx : LogIndicesOk ls.prev (ls.sents ++ ls.uents))
    (Hpa : uint.Z ls.prev.index' ≤ uint.Z ls.applied)
    (Hac : uint.Z ls.applied ≤ uint.Z ls.committed)
    (Hnw : uint.Z ls.committed + 1 < 2^64)
    (H : FirstOk (unappliedLogEnts ls) f)
    (H1 : (unappliedLogEnts ls).countP (fun e => decide (IsConfEnt e)) = 1) :
    (uint.Z f ≤ uint.Z ls.committed ↔ ConfUnapplied ls) := by
  obtain ⟨k, e, Hk, Hc, Hpre, rfl⟩ := H.2 H1
  have Hix := unappliedLogEnts_index Hidx Hpa (by omega) Hk
  have Hn : (((uint.Z (ls.committed + W64 1) - uint.Z (ls.applied + W64 1)).toNat : Nat) : Int) =
      uint.Z ls.committed - uint.Z ls.applied := by
    have Ha : uint.Z (ls.applied + W64 1) = uint.Z ls.applied + 1 := by word
    have Hc1 : uint.Z (ls.committed + W64 1) = uint.Z ls.committed + 1 := by word
    rw [Ha, Hc1]; omega
  unfold ConfUnapplied
  change _ ↔ (∃ e ∈ (unappliedLogEnts ls).take
    ((uint.Z (ls.committed + W64 1) - uint.Z (ls.applied + W64 1)).toNat), IsConfEnt e) ∨ _
  generalize ((uint.Z (ls.committed + W64 1) - uint.Z (ls.applied + W64 1)).toNat) = n at Hn ⊢
  rw [H1]
  simp only [show ¬ (2 ≤ 1) from by omega, or_false]
  constructor
  · intro Hle
    refine ⟨e, ?_, Hc⟩
    apply List.mem_of_getElem?
    rw [List.getElem?_take_of_lt (show k < n by omega)]
    exact Hk
  · rintro ⟨e', He', Hc'⟩
    apply Classical.byContradiction
    intro Hgt
    have Hnk : n ≤ k := by omega
    have Hsub : List.Sublist ((unappliedLogEnts ls).take n) ((unappliedLogEnts ls).take k) := by
      have : ((unappliedLogEnts ls).take k).take n = (unappliedLogEnts ls).take n := by
        rw [List.take_take, Nat.min_eq_left Hnk]
      rw [← this]
      exact List.take_sublist _ _
    have Hpos : 0 < ((unappliedLogEnts ls).take n).countP (fun e => decide (IsConfEnt e)) :=
      List.countP_pos_iff.2 ⟨e', He', by simpa using Hc'⟩
    have := Hsub.countP_le (p := fun e => decide (IsConfEnt e))
    omega


/-- `hasUnappliedConfChanges` is (since the upstream fix for a stale-configuration campaign)

    lo, hi := r.raftLog.applied+1, r.raftLog.lastIndex()+1
    if r.disableConfChangeValidation { hi = r.raftLog.committed + 1 }
    if lo >= hi { return false }
    var first uint64
    count := 0
    pageSize := r.raftLog.maxApplyingEntsSize
    if err := r.raftLog.scan(lo, hi, pageSize, func(ents []*pb.Entry) error {
        for i := range ents {
            if ents[i].GetType() == pb.EntryConfChange || ents[i].GetType() == pb.EntryConfChangeV2 {
                if count == 0 { first = ents[i].GetIndex() }
                if count++; count > 1 { return errBreak }
            }
        }
        return nil
    }); err != nil && err != errBreak {
        r.logger.Panicf(...)
    }
    return count > 1 || count == 1 && first <= r.raftLog.committed

- No loan: the log is inside `ownRaftPhys`, so each read of `r.raftLog.f` loads the
  location through the struct and then takes the log out (`ownRaftPhysC_log_same`) just
  for the field load (`ownRaftLog_struct`); `read_field` above. The log's state pins
  `applied`/`committed`, so every read sees the values the facts (read once up front)
  are about. `lastIndex()` is called on the log taken out the same way.
- `disableConfChangeValidation` is `false` (`raft.wp_load_disableConfChangeValidationC`), so
  `hi` is `lastIndex + 1`: `scan`'s range is `[applied+1, lastIndex+1)`, all of the log past
  `applied`, `unappliedLogEnts` (`scanRange_all`).
- The callback's state (`I`) is `count ↦ cnt` and `first ↦ f` with `FirstOk`: at most one
  conf-change entry so far, `cnt` their number and `f` the index of the one. At the second it
  returns `errBreak` (`B`: `count` is 2, and the range has two conf-change entries). So `scan`
  returns `nil` with `FirstOk` of the whole range, or `errBreak`; the `Panicf` is dead (`errBreak`
  is a pointer error). The answer with one conf-change entry is `first <= committed`, which holds
  exactly when the entry is in `unappliedEnts`, because the log's entries are numbered
  consecutively (`LogIndicesOk`, `oneConf_answer`).

Lean notes: `wp_apply raft.wp_load_raftLogC` does not find the first loads of
`r.raftLog` in this function, so `read_field` binds the load with `wp_bind` and
`iapply`s the lemma. Each `ents[i].GetType()` loads the pointer, `wp_load_slice_index`, and calls
the getter on the entry's `entRO`, `entsBig_lookup`. The range construct's counter and the body's
`i` share a Go name; the body's is renamed `ibp`. The two conf-change cases (`EntryConfChange`,
`EntryConfChangeV2`) run the same code. -/
theorem raft.hasUnappliedConfChanges.wp_proof
    (wp_raftLog_scan : raftLog.scan.spec (GF := GF) (hG := hG))
    (wp_raftLog_lastIndex : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_Entry_GetType : raftpb.Entry.GetType.spec (GF := GF) (hG := hG))
    (wp_Entry_GetIndex : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG)) :
    raft.hasUnappliedConfChanges.spec (GF := GF) (hG := hG) := by
  intro c r id s Hsn Hfla
  wp_start as Hphys
  ihave #Hinit := isInitialized_access $$ Hpkg
  iNamed Hinit
  icases ErrBreak with ⟨%eb, #Heb, %Hebf⟩
  obtain ⟨Hebnz, Hebnew⟩ := Hebf
  -- the log's facts, read once
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hback⟩
  icases ownRaftLog_pure _ _
      (LogIndicesOk s.logst.prev (s.logst.sents ++ s.logst.uents) ∧
       uint.Z s.logst.prev.index' ≤ uint.Z s.logst.applied ∧
       uint.Z s.logst.applied ≤ uint.Z s.logst.committed ∧
       uint.Z s.logst.committed ≤ uint.Z s.logst.prev.index' + (s.logst.sents.length : Int)
         + (s.logst.uents.length : Int) ∧
       uint.Z s.logst.prev.index' + (s.logst.sents.length : Int)
         + (s.logst.uents.length : Int) + 1 < 2^64)
      (fun _ _ Hidx Hnw _ _ Happ Hpap Hcom _ _ => ⟨Hidx, Hpap Hsn, Happ.2, Hcom, Hnw⟩) $$ Hlog
    with ⟨%Hfacts, Hlog⟩
  obtain ⟨Hidx, Hpa, Hac, Hcl, Hnw⟩ := Hfacts
  ihave Hphys := Hback $$ Hlog
  wp_auto
  -- `lo`: `applied + 1`
  read_field
  -- `hi`: `lastIndex() + 1`
  wp_bind (App (Val (GoInstruction (GoLoad (go.GoType.PointerType raftLog.ty)))) (Val _))
  iapply raft.wp_load_raftLogC $$ Hphys
  inext
  iintro Hphys
  wp_pures
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hback⟩
  wp_apply wp_raftLog_lastIndex _ s.logst $$ [$Hlog] as %li ⟨Hlog, %Hli⟩
  ihave Hphys := Hback $$ Hlog
  -- `disableConfChangeValidation` is `false`
  wp_apply raft.wp_load_disableConfChangeValidationC $$ Hphys as Hphys
  have Hrng : scanRange s.logst (s.logst.applied + W64 1) (li + W64 1) = unappliedLogEnts s.logst :=
    scanRange_all Hli Hpa (by word) (by word)
  wp_if_destruct
  · -- `applied = lastIndex`: nothing past `applied`, the answer is `false`
    iapply HΦ
    iframe Hphys
    ipureintro
    have Hemp : unappliedLogEnts s.logst = [] := by
      rw [← Hrng]
      unfold scanRange
      rw [show (uint.Z (li + W64 1) - uint.Z (s.logst.applied + W64 1)).toNat = 0 by word]
      rfl
    have H0 : (unappliedLogEnts s.logst).countP (fun e => decide (IsConfEnt e)) = 0 := by
      rw [Hemp]; rfl
    exact ⟨fun h => (by cases h), fun h => absurd h (noConf_answer H0)⟩
  -- `pageSize`
  read_field
  wp_bind (App (Val (GoInstruction (GoLoad (go.GoType.PointerType raftLog.ty)))) (Val _))
  iapply raft.wp_load_raftLogC $$ Hphys
  inext
  iintro Hphys
  wp_pures
  -- `scan` is specified on `ownRaftLog`
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hback⟩
  have Hrange : uint.Z s.logst.prev.index' + 1 ≤ uint.Z (s.logst.applied + W64 1) ∧
      uint.Z (s.logst.applied + W64 1) ≤ uint.Z (li + W64 1) ∧
      uint.Z (li + W64 1) ≤ uint.Z s.logst.prev.index'
        + (s.logst.sents.length : Int) + (s.logst.uents.length : Int) + 1 := by
    word
  -- (D19i part 1) from `applied + 1`, above the floor
  icases ownRaftLog_fl _ _ $$ Hlog with ⟨%Hflb, Hlog⟩
  have Hlofl : uint.Z s.logst.fl < uint.Z (s.logst.applied + W64 1) := by
    have := Hflb.2.1; word
  wp_func_lits
  wp_apply wp_raftLog_scan _ s.logst (s.logst.applied + W64 1) (li + W64 1) _ _
    (fun acc => iprop(∃ (cnt f : w64), count_ptr ↦ cnt ∗ first_ptr ↦ f ∗
      ⌜sint.Z cnt = (acc.countP (fun e => decide (IsConfEnt e)) : Int) ∧ FirstOk acc f⌝))
    (fun err => iprop(⌜err = eb⌝ ∗
      (∃ (cnt f : w64), count_ptr ↦ cnt ∗ first_ptr ↦ f ∗ ⌜sint.Z cnt = 2⌝) ∗
      ⌜2 ≤ (scanRange s.logst (s.logst.applied + W64 1) (li + W64 1)).countP
        (fun e => decide (IsConfEnt e))⌝)) Hrange Hlofl
    $$ [$Hlog count first] as %err ⟨Hlog, Hres⟩
  · isplitl [count first]
    · iexists W64 0, W64 0
      iframe
      ipureintro
      exact ⟨by simp, FirstOk_nil _⟩
    imodintro
    unfold scanClosure
    iintro %sl %acc %es %dq
    iintro %Ψ
    imodintro
    iintro ⟨Hes, %Hpg, ⟨%cnt0, %f0, Hc, Hfi, %Hcf0⟩⟩ HΨ
    obtain ⟨_, Hpre⟩ := Hpg
    wp_auto
    rename_i ibp
    irename: (ibp ↦ (_ : w64)) => ib
    iunfold entsPts at Hes
    icases Hes with ⟨%ls, Hsl, #Hbig⟩
    ihave %Hslen := ownSlice_len $$ Hsl
    ihave %Hbl := entsBig_length $$ Hbig
    ihave IH : iprop(∃ (k m cnt f : w64), "i" ∷ i_ptr ↦ k ∗ "ib" ∷ ibp ↦ m ∗
        "Hsl" ∷ sl ↦*{dq} ls ∗ "Hc" ∷ count_ptr ↦ cnt ∗ "Hfi" ∷ first_ptr ↦ f ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ (es.length : Int)⌝ ∗
        "%Hcnt" ∷ ⌜sint.Z cnt = ((acc ++ es.take (sint.Z k).toNat).countP
            (fun e => decide (IsConfEnt e)) : Int) ∧
          FirstOk (acc ++ es.take (sint.Z k).toNat) f⌝)
      $$ [i ib Hsl Hc Hfi]
    · iexists W64 0, zero_val w64, cnt0, f0
      iframe
      ipureintro
      refine ⟨by word, ?_⟩
      simpa using Hcf0
    wp_for IH
    wp_if_destruct
    · have Hlt : sint.Z k < sint.Z sl.len := by
        exact Hif
      list_elem es (sint.nat k) as e
      ihave ⟨%l, %Hl, #He⟩ := entsBig_lookup ls es (sint.nat k) e He_lookup $$ Hbig
      have Hstep : acc ++ es.take (sint.Z (k + W64 1)).toNat =
          acc ++ es.take (sint.Z k).toNat ++ [e] := by
        rw [show (sint.Z (k + W64 1)).toNat = (sint.Z k).toNat + 1 by word,
          List.take_add_one, He_lookup]
        simp
      -- the range construct's own read of `ents[j]`
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by word))]
      wp_apply wp_load_slice_index sl (sint.Z k) ls dq l (by word) $$ [Hsl] with Hsl
      · iframe
        ipureintro
        exact Hl
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by word))]
      wp_apply wp_load_slice_index sl (sint.Z k) ls dq l (by word) $$ [Hsl] with Hsl
      · iframe
        ipureintro
        exact Hl
      wp_apply wp_Entry_GetType.1 l DFrac.discard e $$ [$He] with -
      by_cases H1 : e.Type' = W32 1
      · -- `EntryConfChange`
        have Hconf : IsConfEnt e := Or.inl H1
        rw [decide_eq_true H1]
        wp_auto
        wp_if_destruct
        · -- the first conf-change entry: `first = ents[i].GetIndex()`
          have H0 : (acc ++ es.take (sint.Z k).toNat).countP (fun e => decide (IsConfEnt e)) = 0 := by
            have := Hcnt.1; word
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by word))]
          wp_apply wp_load_slice_index sl (sint.Z k) ls dq l (by word) $$ [Hsl] with Hsl
          · iframe
            ipureintro
            exact Hl
          wp_apply wp_Entry_GetIndex.1 l DFrac.discard e $$ [$He] with -
          wp_for_post
          iframe
          iexists k + W64 1, k, W64 0 + W64 1, e.Index'
          iframe
          ipureintro
          refine ⟨by word, ?_⟩
          rw [Hstep]
          refine ⟨?_, FirstOk_conf0 H0 Hconf⟩
          have H1e : [e].countP (fun e => decide (IsConfEnt e)) = 1 := by simp [Hconf]
          rw [List.countP_append, H0, H1e]
          word
        · -- a later conf-change entry: the second, `errBreak`
          have Hc0 : cnt ≠ W64 0 := by
            exact Hif
          have H1 : (acc ++ es.take (sint.Z k).toNat).countP (fun e => decide (IsConfEnt e)) = 1 := by
            have := Hcnt.1; have := Hcnt.2.1
            have : sint.Z cnt ≠ 0 := fun h => Hc0 (by word)
            omega
          wp_if_destruct
          · wp_for_post
            iapply HΨ
            isplitl [Hsl]
            · iunfold entsPts; iexists ls; iframe Hsl Hbig
            iright
            isplitr
            · ipureintro; exact Hebnz
            isplitr
            · ipureintro; rfl
            isplitl [Hc Hfi]
            · iexists cnt + W64 1, f
              iframe
              ipureintro
              have := Hcnt.1
              word
            ipureintro
            have Hpre2 : acc ++ es.take (sint.Z k).toNat ++ [e] <+: scanRange s.logst (s.logst.applied + W64 1) (li + W64 1) := by
              rw [← Hstep]
              refine List.IsPrefix.trans ?_ Hpre
              exact (List.prefix_append_right_inj acc).2 (List.take_prefix _ _)
            have := Hpre2.sublist.countP_le (p := fun e => decide (IsConfEnt e))
            have H1e : [e].countP (fun e => decide (IsConfEnt e)) = 1 := by simp [Hconf]
            rw [List.countP_append, H1, H1e] at this
            exact this
          · exfalso
            have Hng : ¬ sint.Z (cnt + W64 1) > 1 := by
              exact Hif
            have := Hcnt.1
            apply Hng
            word
      rw [decide_eq_false H1]
      wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by word))]
      wp_apply wp_load_slice_index sl (sint.Z k) ls dq l (by word) $$ [Hsl] with Hsl
      · iframe
        ipureintro
        exact Hl
      wp_apply wp_Entry_GetType.1 l DFrac.discard e $$ [$He] with -
      by_cases H2 : e.Type' = W32 2
      · -- `EntryConfChangeV2`
        have Hconf : IsConfEnt e := Or.inr H2
        rw [decide_eq_true H2]
        wp_auto
        wp_if_destruct
        · -- the first conf-change entry: `first = ents[i].GetIndex()`
          have H0 : (acc ++ es.take (sint.Z k).toNat).countP (fun e => decide (IsConfEnt e)) = 0 := by
            have := Hcnt.1; word
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by word))]
          wp_apply wp_load_slice_index sl (sint.Z k) ls dq l (by word) $$ [Hsl] with Hsl
          · iframe
            ipureintro
            exact Hl
          wp_apply wp_Entry_GetIndex.1 l DFrac.discard e $$ [$He] with -
          wp_for_post
          iframe
          iexists k + W64 1, k, W64 0 + W64 1, e.Index'
          iframe
          ipureintro
          refine ⟨by word, ?_⟩
          rw [Hstep]
          refine ⟨?_, FirstOk_conf0 H0 Hconf⟩
          have H1e : [e].countP (fun e => decide (IsConfEnt e)) = 1 := by simp [Hconf]
          rw [List.countP_append, H0, H1e]
          word
        · -- a later conf-change entry: the second, `errBreak`
          have Hc0 : cnt ≠ W64 0 := by
            exact Hif
          have H1 : (acc ++ es.take (sint.Z k).toNat).countP (fun e => decide (IsConfEnt e)) = 1 := by
            have := Hcnt.1; have := Hcnt.2.1
            have : sint.Z cnt ≠ 0 := fun h => Hc0 (by word)
            omega
          wp_if_destruct
          · wp_for_post
            iapply HΨ
            isplitl [Hsl]
            · iunfold entsPts; iexists ls; iframe Hsl Hbig
            iright
            isplitr
            · ipureintro; exact Hebnz
            isplitr
            · ipureintro; rfl
            isplitl [Hc Hfi]
            · iexists cnt + W64 1, f
              iframe
              ipureintro
              have := Hcnt.1
              word
            ipureintro
            have Hpre2 : acc ++ es.take (sint.Z k).toNat ++ [e] <+: scanRange s.logst (s.logst.applied + W64 1) (li + W64 1) := by
              rw [← Hstep]
              refine List.IsPrefix.trans ?_ Hpre
              exact (List.prefix_append_right_inj acc).2 (List.take_prefix _ _)
            have := Hpre2.sublist.countP_le (p := fun e => decide (IsConfEnt e))
            have H1e : [e].countP (fun e => decide (IsConfEnt e)) = 1 := by simp [Hconf]
            rw [List.countP_append, H1, H1e] at this
            exact this
          · exfalso
            have Hng : ¬ sint.Z (cnt + W64 1) > 1 := by
              exact Hif
            have := Hcnt.1
            apply Hng
            word
      rw [decide_eq_false H2]
      wp_auto
      wp_for_post
      iframe
      iexists k + W64 1, k, cnt, f
      iframe
      ipureintro
      refine ⟨by word, ?_⟩
      have Hnc : ¬ IsConfEnt e := by
        rintro (h | h)
        · exact H1 h
        · exact H2 h
      rw [Hstep]
      refine ⟨?_, FirstOk_nonconf Hcnt.2 Hnc⟩
      have H0e : [e].countP (fun e => decide (IsConfEnt e)) = 0 := by simp [Hnc]
      rw [List.countP_append, H0e]
      simpa using Hcnt.1
    · have Hge : ¬ sint.Z k < sint.Z sl.len := by
        exact Hif
      iapply HΨ
      isplitl [Hsl]
      · iunfold entsPts; iexists ls; iframe Hsl Hbig
      ileft
      isplitr
      · ipureintro; rfl
      iexists cnt, f
      iframe
      ipureintro
      rw [List.take_of_length_le (by word)] at Hcnt
      simpa using Hcnt
  ihave Hphys := Hback $$ Hlog
  icases Hres with (⟨%Herr, ⟨%cnt, %f, Hc, Hfi, %Hcf⟩⟩ | ⟨%Hne, %Herr, ⟨%cnt, %f, Hc, Hfi, %Hcf⟩, %H2⟩)
  · -- `scan` returned `nil`: at most one conf-change entry past `applied`
    subst Herr
    rw [Hrng] at Hcf
    wp_auto
    obtain ⟨Hcnt, Hfo⟩ := Hcf
    have Hle := Hfo.1
    wp_if_destruct
    · exfalso
      have Hgt : sint.Z cnt > 1 := by
        exact Hif
      omega
    wp_if_destruct
    · -- one conf-change entry: the answer is `first <= committed`
      have H1 : (unappliedLogEnts s.logst).countP (fun e => decide (IsConfEnt e)) = 1 := by
        word
      read_field
      iapply HΦ
      iframe Hphys
      ipureintro
      rw [← oneConf_answer Hidx Hpa Hac (by word) Hfo H1]
      simp
    · -- none: the answer is `false`
      have H0 : (unappliedLogEnts s.logst).countP (fun e => decide (IsConfEnt e)) = 0 := by
        have Hc1 : cnt ≠ W64 1 := by
          exact Hif
        have : sint.Z cnt ≠ 1 := fun h => Hc1 (by word)
        omega
      iapply HΦ
      iframe Hphys
      ipureintro
      exact ⟨fun h => (by cases h), fun h => absurd h (noConf_answer H0)⟩
  · -- `scan` returned `errBreak`: two conf-change entries, `count` is 2
    subst Herr
    rw [Hrng] at H2
    obtain ⟨ty, p, rfl⟩ := Hebnew
    wp_auto
    wp_if_destruct
    · iapply HΦ
      iframe Hphys
      ipureintro
      exact ⟨fun _ => Or.inr H2, fun _ => rfl⟩
    · exfalso
      have Hng : ¬ sint.Z cnt > 1 := by
        exact Hif
      omega

end proof

end EtcdGrove
end Perennial
