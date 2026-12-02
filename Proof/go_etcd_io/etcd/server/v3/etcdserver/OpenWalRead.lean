/-
(bootstrap restart S2, 2026-12-02, #34's plan) **`openWALFromSnapshot`'s read is the files' records.** The read `σr`
`ReadAll` makes from the files at their newest valid snapshot record (`walReopened`'s `walReadAllOk (d.H.map
WalOpG.toM) d.cut s σr`) has the hard state of the files' records `σ` (`walFilesFacts`' `walRead Hs = some σ`) and
their entries wrapped (`σ`'s are raft's, unwrapped: `walSrvHist`). Over `WalEnc.walReadAt_cut` from the files'
start and `walReadR_eq_openPos` from a later file, whose snapshot record `s` is a live one (`walValidSnaps`); the
history's facts carried across the entries' unwrapping (`walRead_map`, `walCommitLe_of_mapE`, `walNoMax_of_mapE`).
`OpenWalDefs.lean`'s bridge (2) to `wal.restartOk`, and what `catchUpWithBackend`'s commit premise needs. Pure;
defs tier. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLinkPure
public import Proof.go_etcd_io.etcd.server.v3.storage.WalHistLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **The fold's commit-le survives an index-preserving map of the entries** (read back). -/
theorem walCommitLe_of_mapE (f : EntryM → EntryM) (hf : ∀ e, (f e).Index' = e.Index') {I : WalHist}
    (h : walCommitLe (I.map (walOpMapE f))) : walCommitLe I := by
  unfold walCommitLe at h ⊢
  rw [walLastHS_map, walLive_map] at h
  have hk : (walKeep (uint.nat (walLastHS I).Commit') ∘ walOpMapE f) =
      walKeep (uint.nat (walLastHS I).Commit') := by
    funext o; cases o <;> rfl
  rw [List.filter_map, hk] at h
  intro n τ' hτ
  have h0 : storMapE f walFresh = walFresh := rfl
  have := h n (storMapE f τ') (by
    rw [← List.map_take, ← h0, walFoldChkFrom_map f hf, hτ]; rfl)
  unfold StorContents.commit StorContents.last at this ⊢
  rw [storMapE_b] at this
  simpa [storMapE] using this

/-- **No entry or snapshot record at the largest index** after a map that keeps indices, from an index bound. -/
theorem walNoMax_of_mapE (f : EntryM → EntryM) (hf : ∀ e, (f e).Index' = e.Index') {I : WalHist} {B : Nat}
    (hB : B < 2 ^ 64 - 1) (h : walIdxLe B (I.map (walOpMapE f))) : ¬ walHasMaxIdx I := by
  rintro ⟨o, ho, hm⟩
  cases o with
  | save hs es =>
    obtain ⟨e, he, hx⟩ := hm
    have := h.1 hs (es.map f) (f e) (List.mem_map_of_mem (f := walOpMapE f) ho) (List.mem_map_of_mem he)
    rw [hf] at this
    omega
  | snap m al =>
    have := h.2 m al (List.mem_map_of_mem (f := walOpMapE f) ho)
    simp only at hm
    omega
  | drop _ => exact hm

/-- **`openWALFromSnapshot`'s read is the files' records**: the hard state the same, the entries the files' wrapped
ones (see the file header). -/
theorem walReopenRead_eq {id cid : w64} {σ : StorContents} {Hs : WalHist} {s : w64 × w64} {d : WalDur}
    {σr : StorContents} (hf : walFilesFacts id cid σ Hs s d)
    (hr : WalEnc.walReadAllOk (d.H.map WalOpG.toM) d.cut s σr) :
    σr.hs = σ.hs ∧ σr.ents.map walEntUnwrap = σ.ents := by
  obtain ⟨hHs, hrd, hcl, -, hidx, -, -, -, -⟩ := hf
  have hHsI : Hs = (d.H.map WalOpG.toM).map (walOpMapE walEntUnwrap) := by rw [← hHs]; rfl
  subst hHsI
  generalize d.H.map WalOpG.toM = I at hrd hcl hidx hr
  rw [walRead_map walEntUnwrap walEntUnwrap_index] at hrd
  obtain ⟨σ0, hr0, rfl⟩ := Option.map_eq_some_iff.1 hrd
  have hcl0 : walCommitLe I := walCommitLe_of_mapE walEntUnwrap walEntUnwrap_index hcl
  obtain ⟨k, -, hk, hsk, hat⟩ := hr
  obtain ⟨σk, hcut, e1, e2⟩ := WalEnc.walReadAt_cut hsk (fun _ => ⟨hcl0, σ0, hr0⟩) hat
  have hk0 : σk = σ0 := by
    by_cases hk0 : k = 0
    · subst hk0
      rw [walReadCut_zero, hr0] at hcut
      exact (Option.some.inj hcut).symm
    · have hmax : ¬ walHasMaxIdx I :=
        walNoMax_of_mapE walEntUnwrap walEntUnwrap_index (B := 2 ^ 61 - 1) (by decide) hidx
      have hmem := walNewestPair_mem hsk.symm
      unfold walValidSnaps at hmem
      simp only [hk0, ↓reduceIte, List.nil_append] at hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨o, ho, hos⟩ := hmem
      cases o with
      | save _ _ => cases hos
      | drop _ => cases hos
      | snap m al =>
        simp only at hos
        split at hos
        · rename_i hle
          cases hos
          obtain ⟨j, hj, hjd⟩ := walLive_getElem?_of_mem ho
          rw [List.getElem?_drop] at hj
          rw [List.drop_drop] at hjd
          exact walReadR_eq_openPos (p := k) hk hmax
            ⟨k + j, m, al, hj, rfl, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hjd⟩
            hle hcl0 hr0 ⟨k, Nat.le_refl _, hcut⟩
        · cases hos
  subst hk0
  refine ⟨e1.symm, ?_⟩
  simp only [storMapE]
  rw [e2]

end pure

end EtcdGrove
end Perennial
