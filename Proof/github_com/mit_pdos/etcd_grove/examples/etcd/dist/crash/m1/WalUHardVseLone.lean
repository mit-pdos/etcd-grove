/- Lean-first (no Rocq counterpart).

**W02 `hVseTorn`, the pure scan** (I-W; #92 7693096177): `ValidSnapshotEntries`' torn result over a WAL that wrote
nothing (`walNzH dH = []`) whose pre-crash history `H0` holds a lone snapshot record at most (`snapLone H0`, what
a history at synced mark 0 holds: `SnapLoneK`, `snapLone_of_histOk`) has only the genesis pair `(0, 0)` as its
newest valid pair: a torn snapshot record is `H0`'s last op, every saved state before it commits below its index
(`scan_commit_le`), so it is never at or below the scan's last commit.

Defs tier: pure lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalPreRec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

open Iris go_etcd_io.raft.v3 WalEnc WalFs

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-W) **A lone snapshot record bounds every saved commit of `H0` below its index.** -/
theorem snapLone_savesLe {H0 : List (WalOpG WalEnt)} (hl : snapLone H0) {A B : List (WalOpG WalEnt)}
    {m : SnapshotMetadataM} {al : Bool} (hH : H0 = A ++ WalOpG.snap m al :: B) :
    0 < uint.nat m.Index' ∧ SavesLe (uint.nat m.Index' - 1) (H0.map WalOpG.toM) := by
  have hk : H0[A.length]? = some (WalOpG.snap m al) := by simp [hH]
  obtain ⟨hlen, hpos, hpre⟩ := hl A.length m al hk
  refine ⟨hpos, ?_⟩
  have hB : B = [] := by
    have : H0.length = A.length + 1 + B.length := by simp [hH]; omega
    exact List.eq_nil_of_length_eq_zero (by omega)
  have htake : H0.take A.length = A := by simp [hH]
  rw [htake] at hpre
  intro h es hm he
  obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
  rw [hH, hB] at hq
  rcases List.mem_append.1 hq with hA | hs
  · obtain ⟨h', rfl, hc⟩ := hpre q hA
    simp only [WalOpG.toM, List.map_nil] at hqe
    injection hqe with e1 _
    subst e1
    omega
  · simp only [List.mem_singleton] at hs
    subst hs
    cases hqe

/-- (I-W) **The torn scan of a WAL that wrote nothing over a lone-snapshot pre-crash history has newest pair
`(0, 0)`.** -/
theorem scan_lone_zero (H0 dH : List (WalOpG WalEnt)) (os : WalHist) (hz : walNzH dH = []) (hl : snapLone H0)
    (hos : ∀ o ∈ os, tornRowPin dH H0 o) :
    walNewestPair (walValidSnaps (dH.map WalOpG.toM ++ os) 0) = some (W64 0, W64 0) := by
  suffices hnil : (walLive ((dH.map WalOpG.toM ++ os).drop 0)).filterMap (fun o => match o with
      | .snap m _ => if uint.nat m.Index' ≤ uint.nat (walLastHS (dH.map WalOpG.toM ++ os)).Commit'
          then some (m.Index', m.Term') else none
      | _ => none) = [] by
    unfold walValidSnaps
    simp only [↓reduceIte]
    erw [hnil]; rfl
  apply List.eq_nil_iff_forall_not_mem.2
  intro p hp
  obtain ⟨o, ho, hpo⟩ := List.mem_filterMap.1 hp
  have hmem : o ∈ dH.map WalOpG.toM ++ os := by
    have := walLive_sub _ o ho
    simpa using this
  cases o with
  | save _ _ => cases hpo
  | drop _ => cases hpo
  | snap m al =>
    dsimp only at hpo
    split at hpo
    case isFalse => cases hpo
    case isTrue hle =>
    rcases List.mem_append.1 hmem with h1 | h2
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h1
      have hzq : walZeroB q = false := by
        cases q with
        | save _ _ => cases hqe
        | snap _ _ => rfl
        | drop _ => cases hqe
      have : q ∈ walNzH dH := List.mem_filter.2 ⟨hq, by simp [hzq]⟩
      rw [hz] at this; cases this
    · obtain ⟨-, A, q, B, hH, -, hv⟩ := hos _ h2
      cases q with
      | save _ _ =>
        simp only [WalOpG.toM, normOp] at hv
        split at hv <;> simp [walOpVse] at hv
      | drop _ => simp [WalOpG.toM, normOp, walOpVse] at hv
      | snap m' al' =>
        simp only [WalOpG.toM, normOp, walOpVse] at hv
        injection hv with e1 e2
        subst e1; subst e2
        obtain ⟨hpos, hS⟩ := snapLone_savesLe hl hH
        have hpre : walNzH dH <+: walNzH H0 := by rw [hz]; exact List.nil_prefix
        have hc := scan_commit_le H0 dH os _ hS hpre hos
        omega

end pure

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
