-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raftLog__slice.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/proof_raftLog__slice.v`.

Lean notes: Goose's `min` is stepped into (`wp_func_call; wp_call`) instead of
Rocq's `func_unfold`. The Rocq `Admitted` (`Hfitsx`, "the log fits in memory") was a
`sorry` here until 2026-10-08; `extend.spec` no longer needs the bound (see it).

raft v3.7 (stage R3, 2026-10-15): the slices are `[]*pb.Entry`, held as `entsRO`/`entsPts`
(`InvPbLog.lean`); the argument is unchanged, `extend`'s fresh slice is frozen read-only with
`entsPts_persist`.
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__slice
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__mustCheckOutOfBounds
public import RaftNoAx.Spec.go_etcd_io.raft.v3.unstable__slice
public import RaftNoAx.Spec.go_etcd_io.raft.v3.limitSize
public import RaftNoAx.Spec.go_etcd_io.raft.v3.entsSize
public import RaftNoAx.Spec.go_etcd_io.raft.v3.extend
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasRaftlogR
public import RaftNoAx.Proof.go_etcd_io.raft.v3.MsgOut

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

/-! Which entries `slice` returns, as list facts: each exit's result is a prefix of
the log from `lo` (`plogFrom`). -/
section prefix_helpers
omit [GooseInterp] [GooseSemantics] go_gctx
variable {A : Type}

private theorem prefix_drop_take (a b : Nat) (l : List A) : (l.take b).drop a <+: l.drop a := by
  rw [List.drop_take]; exact List.take_prefix _ _
private theorem slice_stable_prefix (sents stored uents ese : List A) (k m : Nat)
    (Hs : sents <+: stored) (Hkm : k ≤ m) (Hm : m ≤ sents.length)
    (Hp : ese <+: (stored.take m).drop k) : ese <+: (sents ++ uents).drop k := by
  obtain ⟨r, rfl⟩ := Hs
  rw [List.take_append_of_le_length Hm] at Hp
  rw [List.drop_append_of_le_length (by omega)]
  exact (Hp.trans (prefix_drop_take _ _ _)).trans (List.prefix_append _ _)
private theorem slice_stable_full (sents stored ese : List A) (k : Nat)
    (Hs : sents <+: stored) (_Hk : k ≤ sents.length)
    (Hp : ese <+: (stored.take sents.length).drop k)
    (Hlen : sents.length - k ≤ ese.length) : ese = sents.drop k := by
  obtain ⟨r, rfl⟩ := Hs
  rw [List.take_left] at Hp
  exact Hp.eq_of_length (by have := Hp.length_le; simp at this ⊢; omega)
private theorem slice_unstable_prefix (s u : List A) (a b n : Nat) :
    ((u.take b).drop a).take n <+: (s ++ u).drop (s.length + a) := by
  rw [List.drop_append (l₁ := s), show s.drop (s.length + a) = [] from List.drop_eq_nil_of_le (by omega), List.nil_append,
    show s.length + a - s.length = a by omega]
  exact (List.take_prefix _ _).trans (prefix_drop_take _ _ _)
private theorem slice_both_prefix (s u : List A) (k b n : Nat) (Hk : k ≤ s.length) :
    s.drop k ++ ((u.take b).drop 0).take n <+: (s ++ u).drop k := by
  rw [List.drop_append_of_le_length Hk, List.drop_zero]
  exact (List.prefix_append_right_inj _).2 ((List.take_prefix _ _).trans (List.take_prefix _ _))

end prefix_helpers

/-! (out_size C3) The cut of the concatenation `extend(ents, unstable)` returns. -/
section cut_helpers
omit [GooseInterp] [GooseSemantics] go_gctx

/-- A sized batch cut at a `maxSize` at most `entsCutMax` sums to less than `2^33`. -/
private theorem cut_sum_lt (m : w64) (cs : List EntryC) (hok : ∀ c ∈ cs, entSizeOk c)
    (hc : entsCut m cs) (hm : uint.nat m ≤ entsCutMax) : (cs.map entrySize).sum < 2 ^ 33 := by
  rcases hc with h | h
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h
    have := entrySize_lt_of_ok c (hok c (by simp))
    simpa using this
  · unfold entsCutMax at hm; omega

/-- `extend(ents, unstable)`'s cut: the stable part `a` (cut at `maxSize`, of size `sz1 < maxSize`)
and the unstable part `b` (cut at `maxSize - sz1`), unless `b` is one entry that `slice` checked
fits (`sz1 + sz2 ≤ maxSize`). -/
private theorem extend_cut (maxSize sz1 : w64) (a b : List EntryC)
    (hokA : ∀ c ∈ a, entSizeOk c) (hokB : ∀ c ∈ b, entSizeOk c)
    (hm : uint.nat maxSize ≤ entsCutMax) (hcA : entsCut maxSize a)
    (hsz1 : (a.map entrySize).sum < 2 ^ 64 → uint.nat sz1 = (a.map entrySize).sum)
    (hlt : ¬uint.Z maxSize ≤ uint.Z sz1)
    (hcB : uint.nat (maxSize - sz1) ≤ entsCutMax → entsCut (maxSize - sz1) b)
    (hB : b.length ≠ 1 ∨ ∃ sz2 : w64,
      ((b.map entrySize).sum < 2 ^ 64 → uint.nat sz2 = (b.map entrySize).sum) ∧
      ¬uint.Z maxSize < uint.Z (sz1 + sz2)) :
    entsCut maxSize (a ++ b) := by
  have hA := cut_sum_lt maxSize a hokA hcA hm
  have e1 := hsz1 (by omega)
  have hsub : uint.nat (maxSize - sz1) = uint.nat maxSize - uint.nat sz1 := by word
  have hlt' : uint.nat sz1 < uint.nat maxSize := by word
  have hm' : uint.nat (maxSize - sz1) ≤ entsCutMax := by rw [hsub]; omega
  have hcB' := hcB hm'
  have hb := cut_sum_lt _ b hokB hcB' hm'
  right
  rw [List.map_append, List.sum_append]
  rcases hB with hne | ⟨sz2, h2, hov⟩
  · rcases hcB' with h | h
    · exact absurd h hne
    · omega
  · have e2 := h2 (by omega)
    unfold entsCutMax at hm
    have hadd : uint.Z (sz1 + sz2) = uint.Z sz1 + uint.Z sz2 := by word
    word

end cut_helpers

/-- The body has three shapes of exit, and the range premise kills every error path on
the way:

- `lo >= unstable.offset`: the result is `limitSize(u.slice(lo, hi))`, re-sliced as
  `ents[0:len:len]`. `u.slice` hands out a read-only sub-slice, `limitSize` a prefix of
  that, and the three-index re-slice is the same pointer and length again -- so the
  read-only points-to travels through `entsPts_same_ptr_len` (`LemmasRaftlogR.lean`).
- `lo < unstable.offset` and `cut = min(hi, offset)`: `Storage.Entries` hands out the
  stable part, read-only. `cut` needs a case split (the builtin `min` is stepped into).
  Four of the exits return exactly that slice.
- the fifth exit is `extend(ents, unstable)`: a freshly allocated concatenation, made
  read-only before it is returned.

Nothing is lent, so every exit re-seals the log as it found it (`reseal_raftLog`).

Dead paths: `mustCheckOutOfBounds` returns `nil` (its own spec), `lo = hi` is excluded
by `lo < hi`, and `err = ErrCompacted` / `err = ErrUnavailable` are excluded because
`Storage.Entries` returns `interface.nil` and `isInitialized` (`Base.lean`, reached with
`isInitialized_access`) says both globals are non-nil. That is what makes the `Panicf`
and the bare `panic` unreachable.

**The former admission (`Hfitsx`, resolved 2026-10-08).** `extend` computes
`need := len(dst) + len(vals)` as a Go `int`, and its spec used to ask for
`|ents| + |unstable| < 2^63`. That bound is not derivable from the predicates:
`isStorageD`'s `Hbounded` gives `prev.index + |sents| < 2^61`, `ownSlice_len` gives
`|uents| < 2^63`, and their sum clears `2^64` but not `2^63` -- the arithmetic
`InvRaftlog.lean`'s `Hnowrap` comment describes (tightening `Hnowrap` to `2^63` was
tried on 2026-09-20 and reverted: `raft.appendEntry` cannot re-establish a bound below
`2^63` across an `append`). So the Rocq script admits it (`Admitted. (* Trusted *)`,
"the log fits in memory"), and so did this file. The resolution is in `extend`'s spec:
past `2^63` the Go `int` wraps negative, the code takes its `append` branch, and the
`append` model assumes no length overflow -- the very assumption the admission stated
-- so `extend.spec` holds without the bound and nothing is admitted here. -/
theorem raftLog.slice.wp_proof
    (wp_raftLog_mustCheckOutOfBounds : raftLog.mustCheckOutOfBounds.spec (GF := GF) (hG := hG))
    (wp_unstable_slice : unstable.slice.spec (GF := GF) (hG := hG))
    (wp_limitSize : limitSize.spec (GF := GF) (hG := hG))
    (wp_entsSize : entsSize.spec (GF := GF) (hG := hG))
    (wp_extend : extend.spec (GF := GF) (hG := hG)) :
    raftLog.slice.spec (GF := GF) (hG := hG) := by
  intro l ls lo hi maxSize k Hrange
  obtain ⟨Hr1, Hr2, Hr3⟩ := Hrange
  have Hmc : uint.Z ls.prev.index' + 1 ≤ uint.Z lo ∧ uint.Z lo ≤ uint.Z hi ∧
      uint.Z hi ≤ uint.Z ls.prev.index' + (ls.sents.length : Int) + (ls.uents.length : Int) + 1 :=
    ⟨Hr1, by omega, Hr3⟩
  wp_start as H
  iNamed H
  ihave #Hinit := isInitialized_access $$ Hpkg
  iNamed Hinit
  -- `err == ErrCompacted` and `err == ErrUnavailable` reduce to a `match` on the
  -- global's value, not to a `decide`, so the two globals have to be case-split;
  -- `isInitialized` says neither is `interface.nil`.
  cases errCompacted with
  | nil => exact absurd rfl HErrCompacted
  | ok ec =>
  cases errUnavailable with
  | nil => exact absurd rfl HErrUnavailable
  | ok eu =>
  wp_auto
  wp_apply wp_raftLog_mustCheckOutOfBounds l ls lo hi k Hmc
    $$ [$Hlog $Hk] as %err0 ⟨Hlog, Herr0⟩
  icases Herr0 with (⟨%Herr0, %Hklo⟩ | ⟨%Hlo0, #Herr0, #Hcut0⟩)
  rotate_left
  · -- (D19i part 1) `ErrCompacted` from the bounds check: returned
    icombine Herr0 ErrCompacted gives %Heq0
    subst Heq0
    wp_auto
    iapply HΦ $$ %slice.nil %([] : List EntryM) %(GoInterface.ok ec)
    iframe Hlog
    iright
    iframe Herr0 Hcut0
    ipureintro; exact ⟨rfl, Hlo0⟩
  subst Herr0
  wp_auto
  rw [decide_eq_false (by rintro rfl; omega)]
  wp_auto
  iNamed Hlog
  ihave %Hulen := entsPtsZ_len _ _ _ _ $$ Huents
  wp_auto
  wp_if_destruct
  · -- the result lies entirely in the unstable suffix
    have Hus : uint.Z lv.unstable'.offset' ≤ uint.Z lo ∧ uint.Z lo < uint.Z hi ∧
        uint.Z hi ≤ uint.Z lv.unstable'.offset' + (ls.uents.length : Int) := by omega
    have Hnwu : uint.Z lv.unstable'.offset' + (ls.uents.length : Int) < 2 ^ 64 := by omega
    lend_unstable
    wp_apply wp_unstable_slice _ (unstableOf lv ls) _ _ Hus Hnwu $$ [$Hun]
      as %s0 %es0 ⟨Hun, #Hs0, %Hes0p⟩
    obtain ⟨Hlen0, Hin0, Hcap0, Hes0⟩ := Hes0p
    icases entsPtsZ_entsPtsC _ _ _ _ $$ Hs0 with ⟨%cs0, #Hs0c, %Hcs0⟩
    wp_apply wp_limitSize $$ [$Hs0c] as %s1 %nlim ⟨%Hn1c, #Hs1c, -⟩
    ihave #Hs1 := entsPtsC_entsPts _ _ _ _ (es0.take nlim) (by rw [List.map_take, Hcs0]) $$ Hs1c
    have Hn1 : nlim ≤ es0.length ∧ (es0 ≠ [] → 1 ≤ nlim) := by
      rw [← Hcs0, List.length_map]
      exact ⟨Hn1c.1, fun h => Hn1c.2.1 (fun h' => h (by rw [h']; rfl))⟩
    ihave %Hs1len := entsPts_len $$ Hs1
    ihave %Hs1wf := entsPts_wf $$ Hs1
    have Hne0 : es0 ≠ [] := by
      intro h; rw [h] at Hlen0; simp at Hlen0; omega
    have Hn1b := Hn1.2 Hne0
    have Hnetake : es0.take nlim ≠ [] := by
      intro h
      rw [List.take_eq_nil_iff] at h
      rcases h with h | h
      · omega
      · exact Hne0 h
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z s1.len ∧
      sint.Z s1.len ≤ sint.Z s1.len ∧ sint.Z s1.len ≤ sint.Z s1.cap by word)]
    wp_auto
    have Hnetakec : cs0.take nlim ≠ [] := fun h => Hnetake (by rw [← Hcs0, ← List.map_take, h]; rfl)
    ihave #Hs2 := entsPtsC_same_ptr_len _ s1 (slice.fullSlice s1 Loc (W64 0) s1.len s1.len)
      _ _ Hnetakec (by simp only [slice.fullSlice, sliceIndexRef]; rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0])
      (by simp only [slice.fullSlice]; word) (by simp only [slice.fullSlice]; word) $$ Hs1c
    ihave #Hs2 : entsCutRO (GF := GF) ls.sn.sz maxSize
        (slice.fullSlice s1 Loc (W64 0) s1.len s1.len) (es0.take nlim) $$ []
    · unfold entsCutRO
      iexists cs0.take nlim
      iframe Hs2
      ipureintro; exact ⟨by rw [List.map_take, Hcs0], Hn1c.2.2.1⟩
    reopen_unstable
    ihave Hcap := ownSliceCap_empty (V := Loc)
      (slice.fullSlice s1 Loc (W64 0) s1.len s1.len) rfl
      (by simp only [slice.fullSlice]; word)
    iapply HΦ $$ %_ %(es0.take nlim) %interface.nil
    isplitl [Hl HStorage Huents Huents_cap]
    · reseal_raftLog
    ileft
    iframe Hs2 Hcap
    isplitr
    · ipureintro; rfl
    ipureintro
    refine ⟨Hnetake, ?_, ?_, ?_, Hklo⟩
    · rw [List.length_take]; omega
    · intro e He
      exact List.mem_append_right _ (Hin0 e (List.mem_of_mem_take He))
    · rw [Hes0]
      simp only [plogFrom, subslice]
      have Hk : (uint.Z lo - uint.Z ls.prev.index' - 1).toNat =
          ls.sents.length + (uint.Z lo - uint.Z lv.unstable'.offset').toNat := by omega
      rw [Hk]
      exact slice_unstable_prefix _ _ _ _ _
  · -- the result starts in the stable prefix: `lo < unstable.offset`. With a snapshot
    -- pending there is no stable prefix -- `offset` is `ls.prev.index + 1 <= lo` -- so this
    -- branch is dead, and `Storage` is never asked about the shadowed entries.
    rcases Option.eq_none_or_eq_some ls.snap with Hsn | ⟨sid, Hsn⟩
    rotate_left
    · exfalso
      obtain ⟨-, Hs, -⟩ : LogStoreOk (some sid) σ ls.prev ls.sents ls.uents := Hsn ▸ Hstore
      simp only [Hs, List.length_nil, Int.natCast_zero, Int.add_zero] at Hoffset
      omega
    obtain ⟨Hsp, Hstored, -⟩ : LogStoreOk none σ ls.prev ls.sents ls.uents := Hsn ▸ Hstore
    have Hstlen := Hstored.length_le
    take_storage Hsn
    ihave #Hsto : isStorageWith ls.sn.sz (ownStorage ls.sn lv.storage') (storCut lv.storage') (svCert ls.sn) lv.storage' $$ [HisStorage]
    · unfold isStorageD; iexact HisStorage
    unfold isStorageWith
    icases Hsto with ⟨%isv, #Hsto⟩
    iNamed Hsto
    icases Hbounded $$ HStorage with ⟨%Hsb, HStorage⟩
    wp_func_call
    wp_call
    -- every exit that returns the stable part `ese` alone
    have Hfin : ∀ (c : w64) (ese : List EntryM),
        uint.Z c ≤ uint.Z lv.unstable'.offset' → uint.Z c ≤ uint.Z hi →
        ese ≠ [] → (ese.length : Int) ≤ uint.Z c - uint.Z lo →
        (∀ e, e ∈ ese → e ∈ σ.ents.take (uint.Z c - uint.Z ls.prev.index' - 1).toNat) →
        ese <+: (σ.ents.take (uint.Z c - uint.Z ls.prev.index' - 1).toNat).drop
                  (uint.Z lo - uint.Z ls.prev.index' - 1).toNat →
        ese ≠ [] ∧ (ese.length : Int) ≤ uint.Z hi - uint.Z lo ∧
          (∀ e, e ∈ ese → e ∈ ls.sents ++ ls.uents) ∧
          ese <+: plogFrom ls.prev (ls.sents ++ ls.uents) lo ∧
          (ls.snap = none → k < uint.Z lo) := by
      intro c ese Hc1 Hc2 Hne Hlen Hin Hpre
      refine ⟨Hne, by omega, fun e He => List.mem_append_left _
        (stored_take_visible ls.prev ls.sents σ.ents c e Hstored (by omega) (Hin e He)), ?_, Hklo⟩
      simp only [plogFrom]
      exact slice_stable_prefix ls.sents σ.ents ls.uents ese _ _ Hstored (by omega) (by omega) Hpre
    by_cases Hcut : uint.Z hi < uint.Z lv.unstable'.offset'
    · -- cut = hi: the whole range is in storage
      rw [decide_eq_true Hcut]
      wp_auto
      rw [Hstok]
      wp_apply HEntries $$ %σ %lo %hi %maxSize %(GoInterface.ok ec) %(0 : Int) [$HStorage]
        as %se %ese %errE HE
      · isplitr
        · ipureintro; rw [Hsp]; omega
        isplitr
        · ipureintro; exact pendFrom_of_logOk σ ls Hpend Hsn _ (by omega)
        isplitr
        · iexact ErrCompacted
        ileft; ipureintro; omega
      icases HE with (⟨%HerrE, #HcutE, HStorage⟩ | ⟨%HerrE, ⟨%cse, #HseC, %Hcse⟩, %Hpost, HStorage⟩)
      · -- (D19i part 1) the application compacted past `lo`: `ErrCompacted`, returned
        obtain ⟨rfl, HloE⟩ := HerrE
        rw [← Hstok]
        obtain ⟨tyc, pc, Hec⟩ := HErrCompacted_new
        cases Hec
        wp_auto
        iapply HΦ $$ %slice.nil %([] : List EntryM) %(interface.mkOk (go.GoType.PointerType tyc) #pc)
        isplitl [Hl HStorage Huents Huents_cap]
        · reseal_raftLog
        iright
        isplitr
        · ipureintro; exact ⟨rfl, by rw [← Hfl.1]; exact HloE, Hsn⟩
        iframe ErrCompacted
        rw [← Hstor]
        iapply storPast_of_cut
        iexact HcutE
      subst HerrE
      ihave #Hse := entsPtsC_entsPts _ _ _ _ _ Hcse.1 $$ HseC
      ihave #HseZ : entsCutRO (GF := GF) ls.sn.sz maxSize se ese $$ []
      · unfold entsCutRO; iexists cse; iframe HseC; ipureintro; exact Hcse
      rw [Hsp] at Hpost
      rw [← Hstok]
      obtain ⟨Hnee, -, Hlene, Hine, Hcape, Hpre⟩ := Hpost
      wp_auto
      rw [decide_eq_true (by omega)]
      wp_auto
      ihave %Hselen := entsPts_len $$ Hse
      ihave Hcap := ownSliceCap_empty (V := Loc) se Hcape.symm (by omega)
      iapply HΦ $$ %se %ese %interface.nil
      isplitl [Hl HStorage Huents Huents_cap]
      · reseal_raftLog
      ileft
      iframe HseZ Hcap
      isplitr
      · ipureintro; rfl
      ipureintro
      exact Hfin hi ese (by omega) (by omega) Hnee Hlene Hine Hpre
      done
    · -- cut = unstable.offset
      rw [decide_eq_false Hcut]
      wp_auto
      rw [Hstok]
      wp_apply HEntries $$ %σ %lo %lv.unstable'.offset' %maxSize %(GoInterface.ok ec) %(0 : Int) [$HStorage]
        as %se %ese %errE HE
      · isplitr
        · ipureintro; rw [Hsp]; omega
        isplitr
        · ipureintro; exact pendFrom_of_logOk σ ls Hpend Hsn _ (by omega)
        isplitr
        · iexact ErrCompacted
        ileft; ipureintro; omega
      icases HE with (⟨%HerrE, #HcutE, HStorage⟩ | ⟨%HerrE, ⟨%cse, #HseC, %Hcse⟩, %Hpost, HStorage⟩)
      · -- (D19i part 1) the application compacted past `lo`: `ErrCompacted`, returned
        obtain ⟨rfl, HloE⟩ := HerrE
        rw [← Hstok]
        obtain ⟨tyc, pc, Hec⟩ := HErrCompacted_new
        cases Hec
        wp_auto
        iapply HΦ $$ %slice.nil %([] : List EntryM) %(interface.mkOk (go.GoType.PointerType tyc) #pc)
        isplitl [Hl HStorage Huents Huents_cap]
        · reseal_raftLog
        iright
        isplitr
        · ipureintro; exact ⟨rfl, by rw [← Hfl.1]; exact HloE, Hsn⟩
        iframe ErrCompacted
        rw [← Hstor]
        iapply storPast_of_cut
        iexact HcutE
      subst HerrE
      ihave #Hse := entsPtsC_entsPts _ _ _ _ _ Hcse.1 $$ HseC
      ihave #HseZ : entsCutRO (GF := GF) ls.sn.sz maxSize se ese $$ []
      · unfold entsCutRO; iexists cse; iframe HseC; ipureintro; exact Hcse
      rw [Hsp] at Hpost
      rw [← Hstok]
      obtain ⟨Hnee, -, Hlene, Hine, Hcape, Hpre⟩ := Hpost
      ihave %Hselen := entsPts_len $$ Hse
      wp_auto
      wp_if_destruct
      · -- `hi <= offset`, i.e. `hi = offset`: the result is exactly the stable part
        ihave Hcap := ownSliceCap_empty (V := Loc) se Hcape.symm (by omega)
        iapply HΦ $$ %se %ese %interface.nil
        isplitl [Hl HStorage Huents Huents_cap]
        · reseal_raftLog
        ileft
        iframe HseZ Hcap
        isplitr
        · ipureintro; rfl
        ipureintro
        exact Hfin _ ese (by omega) (by omega) Hnee Hlene Hine Hpre
      wp_if_destruct
      · -- storage returned fewer entries than asked for: stop there
        ihave Hcap := ownSliceCap_empty (V := Loc) se Hcape.symm (by omega)
        iapply HΦ $$ %se %ese %interface.nil
        isplitl [Hl HStorage Huents Huents_cap]
        · reseal_raftLog
        ileft
        iframe HseZ Hcap
        isplitr
        · ipureintro; rfl
        ipureintro
        exact Hfin _ ese (by omega) (by omega) Hnee Hlene Hine Hpre
      rename_i Hnotshort0
      wp_apply wp_entsSize $$ [$HseC] as %sz1 ⟨-, %Hsz1⟩
      ihave %HseOk := entsPtsC_sized _ _ _ $$ HseC
      wp_if_destruct
      · -- the stable part already reaches `maxSize`
        ihave Hcap := ownSliceCap_empty (V := Loc) se Hcape.symm (by omega)
        iapply HΦ $$ %se %ese %interface.nil
        isplitl [Hl HStorage Huents Huents_cap]
        · reseal_raftLog
        ileft
        iframe HseZ Hcap
        isplitr
        · ipureintro; rfl
        ipureintro
        exact Hfin _ ese (by omega) (by omega) Hnee Hlene Hine Hpre
      have Hus : uint.Z lv.unstable'.offset' ≤ uint.Z lv.unstable'.offset' ∧
          uint.Z lv.unstable'.offset' < uint.Z hi ∧
          uint.Z hi ≤ uint.Z lv.unstable'.offset' + (ls.uents.length : Int) := by omega
      have Hnwu : uint.Z lv.unstable'.offset' + (ls.uents.length : Int) < 2 ^ 64 := by omega
      lend_unstable
      wp_apply wp_unstable_slice _ (unstableOf lv ls) _ _ Hus Hnwu $$ [$Hun]
        as %s0 %es0 ⟨Hun, #Hs0, %Hes0p⟩
      obtain ⟨Hlen0, Hin0, Hcap0, Hes0⟩ := Hes0p
      icases entsPtsZ_entsPtsC _ _ _ _ $$ Hs0 with ⟨%cs0, #Hs0c, %Hcs0⟩
      wp_apply wp_limitSize $$ [$Hs0c] as %s1 %nlim ⟨%Hn1c, #Hs1c, -⟩
      ihave #Hs1 := entsPtsC_entsPts _ _ _ _ (es0.take nlim) (by rw [List.map_take, Hcs0]) $$ Hs1c
      ihave %Hs1Ok := entsPtsC_sized _ _ _ $$ Hs1c
      ihave %Hs1len := entsPts_len $$ Hs1
      have Hn1 : nlim ≤ es0.length ∧ (es0 ≠ [] → 1 ≤ nlim) := by
        rw [← Hcs0, List.length_map]
        exact ⟨Hn1c.1, fun h => Hn1c.2.1 (fun h' => h (by rw [h']; rfl))⟩
      reopen_unstable
      have Hne0 : es0 ≠ [] := by
        intro h; rw [h] at Hlen0; simp at Hlen0; omega
      have Hn1b := Hn1.2 Hne0
      have Hlentake : (es0.take nlim).length = nlim := by rw [List.length_take]; omega
      have Hintake : ∀ e, e ∈ es0.take nlim → e ∈ ls.uents :=
        fun e He => Hin0 e (List.mem_of_mem_take He)
      have Hcapx : sint.Z se.cap < (ese.length : Int) + ((es0.take nlim).length : Int) := by
        have : ((sint.nat se.len : Nat) : Int) = sint.Z se.len := by word
        rw [Hcape, Hselen.1]; omega
      have Hcs1 : (cs0.take nlim).map EntryC.model = es0.take nlim := by rw [List.map_take, Hcs0]
      have Hcapx' : sint.Z se.cap < (cse.length : Int) + ((cs0.take nlim).length : Int) := by
        have h1 := congrArg List.length Hcse.1
        have h2 := congrArg List.length Hcs1
        simp only [List.length_map] at h1 h2
        rw [h1, h2]; exact Hcapx
      -- `Storage.Entries` returned the whole range `[lo, offset)`: the
      -- `len(ents) < cut-lo` fast path was not taken
      have Hese : ese = ls.sents.drop (uint.Z lo - uint.Z ls.prev.index' - 1).toNat := by
        apply slice_stable_full ls.sents σ.ents ese _ Hstored (by omega)
        · rw [show ls.sents.length = (uint.Z lv.unstable'.offset' - uint.Z ls.prev.index' - 1).toNat
            by omega]
          exact Hpre
        · word
      have Hext : ese ++ es0.take nlim ≠ [] ∧
          ((ese ++ es0.take nlim).length : Int) ≤ uint.Z hi - uint.Z lo ∧
          (∀ e, e ∈ ese ++ es0.take nlim → e ∈ ls.sents ++ ls.uents) ∧
          ese ++ es0.take nlim <+: plogFrom ls.prev (ls.sents ++ ls.uents) lo ∧
          (ls.snap = none → k < uint.Z lo) := by
        refine ⟨by simp [Hnee], by rw [List.length_append]; omega, ?_, ?_, Hklo⟩
        · intro e He
          rcases List.mem_append.1 He with He | He
          · exact List.mem_append_left _
              (stored_take_visible ls.prev ls.sents σ.ents _ e Hstored (by omega) (Hine e He))
          · exact List.mem_append_right _ (Hintake e He)
        · rw [Hese, Hes0]
          simp only [plogFrom, subslice, Int.sub_self, Int.toNat_zero]
          exact slice_both_prefix ls.sents ls.uents _ _ _ (by omega)
      wp_if_destruct
      · -- `len(unstable) == 1`: one more size check before giving up
        wp_apply wp_entsSize $$ [$Hs1c] as %sz2 ⟨-, %Hsz2⟩
        wp_if_destruct
        · -- the single unstable entry does not fit
          ihave Hcap := ownSliceCap_empty (V := Loc) se Hcape.symm (by omega)
          iapply HΦ $$ %se %ese %interface.nil
          isplitl [Hl HStorage Huents Huents_cap]
          · reseal_raftLog
          ileft
          iframe HseZ Hcap
          isplitr
          · ipureintro; rfl
          ipureintro
          exact Hfin _ ese (by omega) (by omega) Hnee Hlene Hine Hpre
        iapply wp_fupd
        wp_apply wp_extend _ _ _ cse (cs0.take nlim) _ _ Hcapx' $$ [$HseC $Hs1c]
          as %sx ⟨Hsx, Hsxcap, -, -⟩
        imod entsPtsC_persist _ _ _ _ $$ Hsx with #Hsx
        ihave #Hsx : entsCutRO (GF := GF) ls.sn.sz maxSize sx (ese ++ es0.take nlim) $$ []
        · unfold entsCutRO; iexists cse ++ cs0.take nlim; iframe Hsx
          ipureintro
          refine ⟨by rw [List.map_append, Hcse.1, Hcs1], fun hs hm => ?_⟩
          exact extend_cut maxSize sz1 cse (cs0.take nlim) (HseOk hs) (Hs1Ok hs) hm (Hcse.2 hs hm)
            (Hsz1 hs) (by assumption) (Hn1c.2.2.1 hs) (.inr ⟨sz2, Hsz2 hs, by assumption⟩)
        imodintro
        iapply HΦ $$ %sx %_ %interface.nil
        isplitl [Hl HStorage Huents Huents_cap]
        · reseal_raftLog
        ileft
        iframe Hsx Hsxcap
        isplitr
        · ipureintro; rfl
        ipureintro
        exact Hext
      · iapply wp_fupd
        wp_apply wp_extend _ _ _ cse (cs0.take nlim) _ _ Hcapx' $$ [$HseC $Hs1c]
          as %sx ⟨Hsx, Hsxcap, -, -⟩
        imod entsPtsC_persist _ _ _ _ $$ Hsx with #Hsx
        ihave #Hsx : entsCutRO (GF := GF) ls.sn.sz maxSize sx (ese ++ es0.take nlim) $$ []
        · unfold entsCutRO; iexists cse ++ cs0.take nlim; iframe Hsx
          ipureintro
          refine ⟨by rw [List.map_append, Hcse.1, Hcs1], fun hs hm => ?_⟩
          refine extend_cut maxSize sz1 cse (cs0.take nlim) (HseOk hs) (Hs1Ok hs) hm (Hcse.2 hs hm)
            (Hsz1 hs) (by assumption) (Hn1c.2.2.1 hs) (.inl ?_)
          have h2 := congrArg List.length Hcs1
          simp only [List.length_map] at h2
          rw [h2, Hs1len.1]
          intro h; apply (by assumption : ¬ s1.len = W64 1); word
        imodintro
        iapply HΦ $$ %sx %_ %interface.nil
        isplitl [Hl HStorage Huents Huents_cap]
        · reseal_raftLog
        ileft
        iframe Hsx Hsxcap
        isplitr
        · ipureintro; rfl
        ipureintro
        exact Hext

end proof

end EtcdGrove
end Perennial
