/-
Lean-first (no Rocq counterpart).

# The end of `run`'s `dmu` section (2026-11-01, stage II (j))

After a `Ready`'s storage changes, `dmu`'s invariant at the new image `M'`: the frozen bound raised to
`fz'` (with its record, which the caller builds), the snapshot index's bound raised, the image's hard
state's halves moved to the `Ready`'s, and the batch either recorded (`KdPhase.waiting`: a cut batch,
which `persist` enters when it writes) or entered at once (a commit-only batch: the file's durable
state moves without a write, the file lagging at most in its commit index; the writer is `dmu`'s
also after a crash, the retired state refuted by `run`'s claim).

kvraft (2026-11-22, decision C; drafted with no `.lake`, unchecked): no crashed flag; `dmu` also keeps
the file's handle and call permission (`kdDmuRest`); a commit-only batch is entered through the file's
invariant `kdFileInvK` (outside a write's window: the file keeps its contents, which hold the new
durable state, its commit only moved).
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.ImageLemmas
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.RunInv
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.RunImage
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.DefsLaws

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **A commit-only batch on stored contents**: the durable state's term and vote kept, its commit
moved to one at least the stored one; contents that held it hold the new one. -/
theorem holds_commit_only (S : RaftState) (σ : StorContents) (h : HardStateM)
    (Hh : StorageHolds S σ) (Ht : h.Term' = S.term) (Hv : h.Vote' = S.vote)
    (Hc : σ.commit ≤ uint.nat h.Commit') (Hb : σ.b ≤ uint.nat h.Commit')
    (Hs : ∀ sv, σ.snap = some sv → uint.nat sv.Metadata'.Index' ≤ uint.nat h.Commit') :
    StorageHolds (readyDurable S h none []) σ := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := Hh
  unfold readyDurable
  simp only [Option.map_none, RaftState.next, appendEnts]
  exact ⟨H1, H2, H3, H4.trans Ht.symm, H5.trans Hv.symm, Hb, Hc,
    fun sv hsv => ⟨(H8 sv hsv).1, Hs sv hsv⟩, H9⟩

/-- (2026-11-29, #66) Two file values with the same bytes, the found one accepted by `openStorage`
and the other's contents well-formed, are the same. -/
theorem fileVal_eq (o o1 : Option StorFile) (h : kdFileVal o1 = kdFileVal o)
    (H1 : ∀ f, o1 = some f → KdFileOk f) (H : ∀ f, o = some f → StorWf f) : o1 = o := by
  unfold kdFileVal at h
  cases o1 with
  | none => cases o with
    | none => rfl
    | some f => cases h
  | some f1 => cases o with
    | none => cases h
    | some f =>
      simp only [Option.map_some, Option.some.injEq] at h
      rw [encStor_inj f1 f (H1 f1 rfl).1 (H f rfl) h]

/-- The batch's durable state's term and vote are its hard state's. -/
theorem readyDurable_tv (S : RaftState) (h : HardStateM) (L : Option SnapLoan) (es : List EntryM) :
    (readyDurable S h L es).term = h.Term' ∧ (readyDurable S h L es).vote = h.Vote' ∧
      (readyDurable S h L es).commit = h.Commit' := by
  unfold readyDurable RaftState.next
  cases L <;> exact ⟨rfl, rfl, rfl⟩

/-- Two contents with the same bytes have the same commit index (the bytes start with the hard
state). -/
theorem encStor_commit (f f' : StorFile) (h : encStor f = encStor f') :
    f.hs.Commit' = f'.hs.Commit' := by
  have h1 := congrArg (fun b => (decU64 b).bind (fun p => (decU64 p.2).bind
    (fun q => (decU64 q.2).map Prod.fst))) h
  simp only [encStor, decU64_enc, Option.bind_some, Option.map_some] at h1
  exact Option.some.inj h1

/-- The file's commit index, from its bytes. -/
theorem fileVal_commit (o o' : Option StorFile) (h : kdFileVal o = kdFileVal o') (M : StorFile)
    (Hfb : ∀ f, o = some f → uint.nat f.hs.Commit' ≤ uint.nat M.hs.Commit') :
    (kdContents o').commit ≤ uint.nat M.hs.Commit' := by
  unfold kdFileVal at h
  cases o' with
  | none => simp [kdContents, kdEmpty, StorContents.commit]
  | some f' =>
    cases o with
    | none => cases h
    | some f =>
      simp only [Option.map_some, Option.some.injEq] at h
      have := Hfb f rfl
      simp only [kdContents, StorContents.commit]
      rw [← encStor_commit _ _ h]; exact this

/-- (2026-11-29, #66) **A commit-only batch on the file's contents**: the file (an earlier image of
`M`, `kdDmuInv`'s bound) holds the batch's durable state, the driver's commit index `c` (at least the
image's start, commit and snapshot, `KdImgC`) at most the new one. -/
theorem contents_commit_only (S : RaftState) (o : Option StorFile) (M : StorFile) (c h' : HardStateM)
    (Hfb : ∀ f, o = some f → StorWf f ∧ uint.nat f.hs.Commit' ≤ uint.nat M.hs.Commit' ∧
      uint.nat f.prev ≤ uint.nat M.prev ∧
      uint.nat f.snap.Metadata'.Index' ≤ uint.nat M.snap.Metadata'.Index')
    (HMok : KdFileOk M) (Hmc : KdImgC M c) (Hc : uint.nat c.Commit' ≤ uint.nat h'.Commit')
    (Ht : h'.Term' = S.term) (Hv : h'.Vote' = S.vote) :
    StorageHolds S (kdContents o) → StorageHolds (readyDurable S h' none []) (kdContents o) := by
  intro Hh
  have Hsc := img_snap_le_c M c HMok Hmc
  obtain ⟨⟨-, -, Hmc1⟩, Hmc2, -⟩ := Hmc
  cases o with
  | none =>
    refine holds_commit_only S _ h' Hh Ht Hv ?_ ?_ ?_
    · simp [kdContents, kdEmpty, StorContents.commit]
    · simp [kdContents, kdEmpty, StorContents.b]
    · intro sv hsv; simp [kdContents, kdEmpty] at hsv
  | some f =>
    obtain ⟨-, h1, h2, h3⟩ := Hfb f rfl
    refine holds_commit_only S _ h' Hh Ht Hv ?_ ?_ ?_
    · simp only [kdContents, StorContents.commit]; omega
    · simp only [kdContents, StorContents.b]; omega
    · intro sv hsv
      simp only [kdContents] at hsv
      split at hsv
      · cases hsv
      · cases hsv; omega

end pure

section dmu
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

/-- raft's namespace is open inside the replica's file invariant. -/
theorem kdRaftN_rep (id : w64) : (↑kdRaftN : CoPset) ⊆ ⊤ \ ↑(kdRepN .@ uint.nat id) := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (show "kvdurable_raft" ≠ "kvdurable_rep" by decide) p ⟨hp, nclose_subseteq _ _ p h'⟩⟩

/-- `run`'s claim at `(none, S)` finds the phase idle, at `S`. -/
theorem kd_claim_idle (γ : KdNames) (id : w64) (n : NodeH) (g : GName) (S S0 : RaftState)
    (M : StorFile) (pz : KdPhase) :
    ghostVar g (1 : Qp).half ((none : Option GName), S) ∗ kdPhaseInv (GF := GF) γ id n g S0 M pz ⊢
      ghostVar g (1 : Qp).half ((none : Option GName), S) ∗ ghostVar g (1 : Qp).half ((none : Option GName), S) ∗
        ⌜pz = KdPhase.idle ∧ S0 = S ∧ StorageHolds S (kdContents (some M))⌝ := by
  cases pz with
  | idle =>
    simp only [kdPhaseInv]
    iintro ⟨Hc, Hp, %Hh⟩
    ihave %Hag := ghostVar_agree g _ _ _ _ $$ Hc Hp
    obtain ⟨-, h2⟩ := Prod.mk.inj Hag
    subst h2
    iframe Hc Hp
    ipureintro; exact ⟨trivial, rfl, Hh⟩

/-- (2026-11-29, #66) **A commit-only batch entered at once** (inside `run`'s hold of `dmu`, before its
writes): through the file's invariant, its durable state moved to the batch's (`readyEnter`'s live
half) without a write; the file kept, which holds the new state (`Hfile`: its commit only moved). -/
theorem kd_enter_now (γ : KdNames) (id : w64) (n : NodeH) (fl : KdFileNames) (S : RaftState)
    (o : Option StorFile) (stI stI' : NodeDriverState) (qs : List QMsg)
    (HS : stI.durable = S) (Ho : ∀ f, o = some f → StorWf f)
    (Hfile : StorageHolds S (kdContents o) → StorageHolds stI'.durable (kdContents o)) :
    £ 1 ∗ notCrashed ∗ kdFileInvK γ id fl ∗ kdWriter fl S o ∗
      readyEnter n γ.r.cluster kdRaftN id stI stI' qs ∗ nodeRunning n γ.r.cluster kdRaftN (1 : Qp).half
      ={⊤}=∗
    notCrashed ∗ kdWriter fl stI'.durable o ∗ kdBatchRes γ id n stI' qs ∗
      nodeRunning n γ.r.cluster kdRaftN (1 : Qp).half := by
  iintro ⟨Hlc, Hnc, #HfInv, Hwr, Henter, Hrun⟩
  iunfold kdFileInvK at HfInv
  iinv HfInv with HI Hclose
  imod lc_fupd_elim_later $$ Hlc HI with HI
  iunfold kdFileBody at HI
  icases HI with ⟨%S0, %s0, %pb0, Hds, Hwv, Hb⟩
  -- the crashed side is refuted with the token
  icases Hb with (⟨HrS, Hfs⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold kdWriter at Hwr
  ihave %Hag := ghostVar_agree fl.wr _ _ _ _ $$ Hwr Hwv
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨rfl, rfl, rfl⟩ := Hag
  iunfold kdFileState at Hfs
  icases Hfs with ⟨Hfh, -⟩
  iunfold readyEnter at Henter
  icases Henter with ⟨Henter, -⟩
  iunfold readyEnterLive at Henter
  ihave HrS : raftState γ.r.cluster id stI.durable $$ [HrS]
  · rw [HS]; iexact HrS
  imod Henter $$ %(⊤ \ ↑(kdRepN .@ uint.nat id)) %((1 : Qp).half) %(kdRaftN_rep id) Hnc [$HrS $Hrun]
    with ⟨Hnc, HrS, Hrun, Hdrv, #Hmsgs⟩
  imod ghostVar_update_halves ((stI'.durable, ⟨kdFileVal o, none⟩, none) : KdWv) fl.wr _ _
    $$ Hwr Hwv with ⟨Hwr, Hwv⟩
  -- the file keeps its contents, which hold the new durable state
  ihave Hfh' : fileHolds γ stI'.durable (kdFileVal o) $$ [Hfh]
  · iunfold fileHolds at Hfh
    iunfold fileHolds
    icases Hfh with ⟨%o1, %Ho1, #Hc1⟩
    iexists o1
    iframe Hc1
    ipureintro
    have he : o1 = o := fileVal_eq o o1 Ho1.1.symm Ho1.2.1 Ho
    subst he
    exact ⟨Ho1.1, Ho1.2.1, Hfile Ho1.2.2⟩
  imod Hclose $$ [HrS Hds Hwv Hfh'] with -
  · inext
    iunfold kdFileBody
    iexists stI'.durable, ⟨kdFileVal o, none⟩, none
    iframe Hds Hwv
    ileft
    iframe HrS
    iunfold kdFileState
    isplitl [Hfh']
    · iexact Hfh'
    ipureintro; rfl
  imodintro
  iframe Hnc Hrun
  isplitl [Hwr]
  · iunfold kdWriter; iexact Hwr
  iunfold kdBatchRes
  iframe Hdrv Hmsgs

/-- **The frozen record raised to the delivered log `D'`**: the image's entries up to `fz` were
frozen; those from `fz` to `len D'` are `D'`'s (the batch's durable log's, G14), which the applier's
frozen record (`frozenTo c D'`, `c ≤ fz`) has frozen. -/
theorem frozen_extend (γs : MemStorNames) (p : Nat) (E E' : List EntryM) (c fz : Nat)
    (D' : List LogEntry) (Hc : c ≤ fz) (Hp : p ≤ fz)
    (Htk : E'.take (fz - p) = E.take (fz - p))
    (Hent : ∀ i, fz < i → i ≤ D'.length →
      ∃ x, D'[i - 1]? = some x ∧ E'[i - p - 1]? = some (x.toEntryM (W64 i))) :
    memLog (GF := GF) γs (p + 1) DFrac.discard (E.take (fz - p)) ∗ raft_kvreconf.frozenTo γs c D' ⊢
      memLog γs (p + 1) DFrac.discard (E'.take (max fz D'.length - p)) := by
  iintro ⟨#Hold, #Hf⟩
  by_cases hle : D'.length ≤ fz
  · rw [show max fz D'.length = fz by omega, Htk]; iexact Hold
  rw [show max fz D'.length = D'.length by omega]
  have hlen : D'.length - p ≤ E'.length := by
    obtain ⟨x, -, hx⟩ := Hent D'.length (by omega) (Nat.le_refl _)
    have := (List.getElem?_eq_some_iff.1 hx).1
    omega
  have hsplit : E'.take (D'.length - p) =
      E'.take (fz - p) ++ (LogEntry.toEntries D' 0).drop fz := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < fz - p
    · rw [List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt hj,
        List.getElem?_take_of_lt (by omega)]
    · rw [List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
        show min (fz - p) E'.length = fz - p by omega]
      by_cases hj2 : j < D'.length - p
      · rw [List.getElem?_take_of_lt hj2, List.getElem?_drop]
        obtain ⟨x, hx, hx'⟩ := Hent (p + j + 1) (by omega) (by omega)
        rw [show p + j + 1 - p - 1 = j by omega] at hx'
        rw [hx', show fz + (j - (fz - p)) = p + j + 1 - 1 by omega,
          raft_kvreconf.kvr_toEntries_get D' 0 _ x hx]
        congr 3; push_cast; omega
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none
          (by rw [List.length_drop, raft_kvreconf.kvr_toEntries_length]; omega)]
  rw [hsplit]
  iapply (memLog_app γs (p + 1) DFrac.discard _ _).2
  rw [show (E'.take (fz - p)).length = fz - p by rw [List.length_take]; omega]
  isplitl []
  · rw [Htk]; iexact Hold
  unfold raft_kvreconf.frozenTo
  have hd : (LogEntry.toEntries D' 0).drop c =
      ((LogEntry.toEntries D' 0).drop c).take (fz - c) ++ (LogEntry.toEntries D' 0).drop fz := by
    conv => lhs; rw [← List.take_append_drop (fz - c) ((LogEntry.toEntries D' 0).drop c)]
    rw [List.drop_drop, show c + (fz - c) = fz by omega]
  ihave #Hf' : memLog γs (c + 1) DFrac.discard
      (((LogEntry.toEntries D' 0).drop c).take (fz - c) ++ (LogEntry.toEntries D' 0).drop fz) $$ []
  · rw [← hd]; iexact Hf
  ihave ⟨-, H2⟩ := (memLog_app γs (c + 1) DFrac.discard _ _).1 $$ Hf'
  rw [List.length_take, List.length_drop, raft_kvreconf.kvr_toEntries_length,
    show min (fz - c) (D'.length - c) = fz - c by omega,
    show c + 1 + (fz - c) = p + 1 + (fz - p) by omega]
  iexact H2

end dmu

end kvraft
end EtcdGrove
end Perennial
