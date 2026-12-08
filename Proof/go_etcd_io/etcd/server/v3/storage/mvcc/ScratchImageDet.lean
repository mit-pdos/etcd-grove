/-
SCRATCH (d6 lemma 3a de-risk, 2026-12-08; branch `scratch-d6-3a/2026-12-08`, never lands).

**One data is the image of at most one log among prefix-comparable logs**: `imageOk D L c u` fixes
`L`'s length (its last revision is the largest of the `Key` bucket's last revision and the two
compaction records, all read off `D`), so two logs with images in `D`, one a prefix of the other,
are equal. This is the mvcc half of lemma 3a: it closes 3a only given an image of the saved data at
the saved log (see the report).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreChunks

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace scratch

open go_etcd_io.etcd.server.v3.storage.mvcc

section pure
variable [GooseExts]

theorem recBytes_inj {x y : Option w64} (h : recBytes x = recBytes y) : x = y := by
  cases x <;> cases y <;> simp [recBytes] at h ⊢
  exact congrArg Rev.main (revBytes_inj _ _ _ _ h).2

/-- The image's entries are sorted (a sublist of a well-bounded log's, whose first revision is
empty). -/
theorem ents_ok {L : Log} {ents : List KvEnt} (hb : LogB L) (h0 : L.getD 0 [] = [])
    (hs : ents.Sublist (logEnts L 0 L.length)) : RestoreEntsOk ents :=
  restoreOk_sublist (logEnts_restoreOk L hb.1 hb.2 h0) hs

theorem le_restoreLastRev {ents : List KvEnt} (hs : RestoreEntsOk ents) {e : KvEnt}
    (he : e ∈ ents) : sint.Z e.rev.main ≤ sint.Z (restoreLastRev ents) := by
  cases hl : ents.getLast? with
  | none => simp [List.getLast?_eq_none_iff.1 hl] at he
  | some x =>
    have : restoreLastRev ents = x.rev.main := by simp [restoreLastRev, hl]
    rw [this]
    rcases pairwise_getLast hs.1 he hl with rfl | hlt
    · exact Int.le_refl _
    · unfold Rev.lt at hlt
      rcases hlt with h | ⟨h, -⟩
      · exact Int.le_of_lt h
      · rw [h]; exact Int.le_refl _

theorem restoreLastRev_mem {ents : List KvEnt} (hne : ents ≠ []) :
    ∃ e ∈ ents, restoreLastRev ents = e.rev.main := by
  cases hl : ents.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hne
  | some x => exact ⟨x, List.mem_of_getLast? hl, by simp [restoreLastRev, hl]⟩

/-- Every entry of one cut has its revision among the other cut's, when both make the same bucket. -/
theorem rev_mem_of_bucket {L L' : Log} (hb : LogB L) (hb' : LogB L') {ents ents' : List KvEnt}
    (hs : ents.Sublist (logEnts L 0 L.length)) (hs' : ents'.Sublist (logEnts L' 0 L'.length))
    (hk : ∀ k, (bucketOfEnts ents).lookup k = (bucketOfEnts ents').lookup k)
    {e : KvEnt} (he : e ∈ ents) : ∃ e' ∈ ents', e'.rev = e.rev := by
  have h1 : bucketOfEnts ents !! (e.pair.1) = some e.pair.2 :=
    (bucketOfEnts_lookup_iff L hb hs _ _).2 (List.mem_map.2 ⟨e, he, rfl⟩)
  have h2 : bucketOfEnts ents' !! (e.pair.1) = some e.pair.2 := by
    change (bucketOfEnts ents').lookup _ = _
    rw [← hk]; exact h1
  obtain ⟨e', he', hp⟩ := List.mem_map.1 ((bucketOfEnts_lookup_iff L' hb' hs' _ _).1 h2)
  have hk' : revBytes e'.rev e'.tomb = revBytes e.rev e.tomb := congrArg Prod.fst hp
  exact ⟨e', he', (revBytes_inj _ _ _ _ hk').2⟩

theorem restoreLastRev_eq {L L' : Log} (hb : LogB L) (hb' : LogB L') (h0 : L.getD 0 [] = [])
    (h0' : L'.getD 0 [] = []) {ents ents' : List KvEnt}
    (hs : ents.Sublist (logEnts L 0 L.length)) (hs' : ents'.Sublist (logEnts L' 0 L'.length))
    (hk : ∀ k, (bucketOfEnts ents).lookup k = (bucketOfEnts ents').lookup k) :
    sint.Z (restoreLastRev ents) = sint.Z (restoreLastRev ents') := by
  have ho := ents_ok hb h0 hs
  have ho' := ents_ok hb' h0' hs'
  by_cases hn : ents = []
  · by_cases hn' : ents' = []
    · rw [hn, hn']
    · obtain ⟨e', he', -⟩ := restoreLastRev_mem hn'
      obtain ⟨e, he, -⟩ := rev_mem_of_bucket hb' hb hs' hs (fun k => (hk k).symm) he'
      rw [hn] at he; cases he
  · have hn' : ents' ≠ [] := by
      intro h
      obtain ⟨e, he, -⟩ := restoreLastRev_mem hn
      obtain ⟨e', he', -⟩ := rev_mem_of_bucket hb hb' hs hs' hk he
      rw [h] at he'; cases he'
    obtain ⟨e, he, hre⟩ := restoreLastRev_mem hn
    obtain ⟨e', he', hre'⟩ := restoreLastRev_mem hn'
    obtain ⟨f', hf', hf're⟩ := rev_mem_of_bucket hb hb' hs hs' hk he
    obtain ⟨f, hf, hfre⟩ := rev_mem_of_bucket hb' hb hs' hs (fun k => (hk k).symm) he'
    have a := le_restoreLastRev ho' hf'
    have b := le_restoreLastRev ho hf
    rw [hf're, ← hre] at a
    rw [hfre, ← hre'] at b
    omega

/-- **The image fixes the log's length.** -/
theorem imageOk_length {D : backend.Data} {L L' : Log} {c c' : Int} {u u' : Bool}
    (h : snap.imageOk D L c u) (h' : snap.imageOk D L' c' u') : L.length = L'.length := by
  obtain ⟨rc, ents, hk, hf, hsc, -, -, hcut, -, -, hmax, hb, -, R, hR, -⟩ := h
  obtain ⟨rc', ents', hk', hf', hsc', -, -, hcut', -, -, hmax', hb', -, R', hR', -⟩ := h'
  have h0 : L.getD 0 [] = [] := by rw [hR]; rfl
  have h0' : L'.getD 0 [] = [] := by rw [hR']; rfl
  have hfin : rc.fin = rc'.fin := recBytes_inj (hf.symm.trans hf')
  have hsch : rc.sched = rc'.sched := recBytes_inj (hsc.symm.trans hsc')
  have hrl := restoreLastRev_eq hb hb' h0 h0' hcut.1 hcut'.1 (fun k => (hk k).symm.trans (hk' k))
  have e1 : rc.finRev = rc'.finRev := by unfold CmpRecs.finRev; rw [hfin]
  have e2 : rc.schedRev = rc'.schedRev := by unfold CmpRecs.schedRev; rw [hsch]
  rw [hrl, e1, e2] at hmax
  omega

/-- **Lemma 3a's mvcc half**: images of one data at prefix-comparable logs are at one log. -/
theorem imageOk_prefix_eq {D : backend.Data} {L L' : Log} {c c' : Int} {u u' : Bool}
    (h : snap.imageOk D L c u) (h' : snap.imageOk D L' c' u') (hp : L <+: L') : L = L' :=
  hp.eq_of_length (imageOk_length h h')

end pure

end scratch
end mvcc
end EtcdGrove
end Perennial

/-
Why this alone does not close lemma 3a (scratch note). The draft's 3a,
`srvSavedAt γr k L ∗ ⌜ci S = k⌝ ∗ mvccImage S σ.log ⊢ mvccImage S L`, is false as stated: after entry `i > k`
(a KV put) is bumped and its `Unlock` stays below the batch limit (no commit, so no save), the lock's next holder
has `obsInX` at the current data `S` with `ci S = k`, `mvccImage S σ.log` with `σ.log = L ++ [[put]]`, and the
persistent `srvSavedAt γr k L` from the last save; `imageOk_length` then refutes `mvccImage S L`. With `S` bound
to the saved data (`□ srvHk S`) the statement is true of every reachable state, but its proof needs a fact about
the saved data's `Key` bucket at the save (`imageOk S L`, or just `L.length - 1` = the bucket's last revision
raised to the records), which the hook cannot mint (no `mvccW`/views; in an `Unlock` window `W` comes back after
the hook).
-/
