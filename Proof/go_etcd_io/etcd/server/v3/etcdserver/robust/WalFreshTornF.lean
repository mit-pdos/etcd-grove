/- Lean-first (no Rocq counterpart).

**`wal.ValidSnapshotEntries.tornLawF.law`, proved** (#92 D22, P22; it was an OPEN law, a hypothesis). From
`ValidSnapshotEntries`' spec through lent rows (`wal.ValidSnapshotEntries.wp_filesLent`): at area D's files the durable
history is empty (`walSrvHist d.H = []`) and nothing is cut, so the untorn result is the base pair alone; the torn
result adds torn operations `os`, each standing for an operation of the pre-crash history `H0` (`walPreH`, agreed with
the premise's), which holds no snapshot record (`walNoSnapH`), so no `os` is a snapshot and the result is again the base
pair alone.

Defs tier: the callee spec is a hypothesis.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartVse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- A history with no snapshot operation keeps none live. -/
theorem walLive_noSnap : ∀ (I : WalHist), (∀ o ∈ I, ∀ m al, o ≠ WalOpG.snap m al) →
    ∀ o ∈ walLive I, ∀ m al, o ≠ WalOpG.snap m al
  | [], _ => by simp [walLive]
  | .drop h :: I, hI => by
    simp only [walLive]
    exact walLive_noSnap I (fun o ho => hI o (List.mem_cons_of_mem _ ho))
  | .snap m al :: _, hI => absurd rfl (hI _ List.mem_cons_self m al)
  | .save h es :: I, hI => by
    simp only [walLive]
    intro o ho m al
    rcases List.mem_cons.1 ho with rfl | ho
    · exact fun h => by cases h
    · exact walLive_noSnap I (fun o ho => hI o (List.mem_cons_of_mem _ ho)) o ho m al

/-- **A history with no snapshot operation, read from its start, gives the base pair alone.** -/
theorem walValidSnaps_noSnap (I : WalHist) (hI : ∀ o ∈ I, ∀ m al, o ≠ WalOpG.snap m al) :
    walValidSnaps I 0 = [(W64 0, W64 0)] := by
  unfold walValidSnaps
  simp only [List.drop_zero]
  rw [List.filterMap_eq_nil_iff.2]
  · rfl
  intro o ho
  cases o with
  | save h es => rfl
  | drop h => rfl
  | snap m al => exact absurd rfl (walLive_noSnap I hI _ ho m al)

/-- **A torn operation standing for an operation of a history with no snapshot record is no snapshot.** -/
theorem tornOp_noSnap {H0 : List (WalOpG WalEnt)} (hH : walNoSnapH H0) {k : Nat} {o : WalOp}
    (ho : ∃ o' ∈ (walNzH H0).drop k, ∃ p, walOpVse o = walOpVse (normOp p o'.toM)) :
    ∀ m al, o ≠ WalOpG.snap m al := by
  obtain ⟨o', ho', p, he⟩ := ho
  have hm : o' ∈ H0 := (List.mem_filter.1 (List.mem_of_mem_drop ho')).1
  rintro m al rfl
  cases o' with
  | save h es => simp only [WalOpG.toM, normOp] at he; split at he <;> cases he
  | snap m' al' => exact hH _ hm m' al' rfl
  | drop h => simp [walOpVse, WalOpG.toM, normOp] at he

end pure

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`tornLawF.law` holds** (#92 D22, P22), from `ValidSnapshotEntries`' spec (the callee spec, which the WAL's
`Link` proves: `wal.ValidSnapshotEntries.wp_proof`). -/
theorem tornLawF_holds
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr) :
    wal.ValidSnapshotEntries.tornLawF.law (GF := GF) (hG := hG) := by
  intro _ Ph _ _ Nk Wt RowsT RowsP o lg a iw id cid σ qp dd H0 _ hia hca hpf hNk hrow hH0
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, Hfh, Hw, #Hlent, Harea, #Hpre⟩ HΦ
  wp_apply (wal.ValidSnapshotEntries.wp_filesLent hVSE Nk Wt RowsT RowsP lg a iw _ qp o hia hca hpf hNk hrow)
    $$ [Hfh Harea Hw] as %sl %err ⟨Hfh, Harea, Hw, %x, %hx, Hr⟩
  · iframe; iframe #
  iapply HΦ
  iframe Harea Hfh Hw
  obtain ⟨d, rfl, hf, hcut⟩ := hx
  have hH : d.H = [] := by
    have h1 := hf.1
    unfold walSrvHist at h1
    simpa using h1
  unfold vseOutL
  icases Hr with (%herr | ⟨%d', %ps, %hd', #Hsl, Hs⟩)
  · ileft; ipureintro; exact herr
  cases hd'
  iright
  iexists ps, [(W64 0, W64 0)]
  iframe Hsl
  isplitl
  · icases Hs with (#Hs | ⟨#Ht, %H1, %os, #Hp1, %hos, #Hs⟩)
    · have e : walValidSnaps (d.H.map WalOpG.toM) d.cut = [(W64 0, W64 0)] := by
        rw [hH, hcut]; exact walValidSnaps_noSnap [] (by simp)
      rw [← e]
      iexact Hs
    · icases WalFs.walPreH_agree a.dir H1 H0 $$ Hp1 Hpre with %e
      subst e
      have e : walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut = [(W64 0, W64 0)] := by
        rw [hH, hcut]
        apply walValidSnaps_noSnap
        intro o ho
        simp only [List.map_nil, List.nil_append] at ho
        exact tornOp_noSnap hH0 (hos.2 o ho).2
      rw [← e]
      iexact Hs
  ipureintro
  refine ⟨by simp, fun s hs => ?_⟩
  simp only [List.mem_singleton] at hs
  subst hs
  rfl

end law

end Robust
end EtcdGrove
end Perennial
