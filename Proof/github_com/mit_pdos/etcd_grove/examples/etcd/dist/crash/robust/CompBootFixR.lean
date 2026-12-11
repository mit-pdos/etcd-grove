/- Lean-first (no Rocq counterpart).

# Raft's boot-fix move at a restart (#92 (C); E OK #92 7615988469)

After `bootstrap` (etcd fork `ffcd2bf6`, `bootstrap.go:108`, `bootstrapWALFromSnapshot`) and before `newRaftNode`
(`:670-676`), raft's durable state must be what the WAL now holds. When catch-up wrote (`catchUpWithBackend`,
`:782-833`: case (A) `Save(st)`, `Sync`; case (B) `SaveSnapshot`, `Save(st)`, `Sync`, reopen), the WAL's caught-up
history reads the state raft's boot law moves `S` to (`raftBootFix S ci e.term rt`, `bootFixOf`); otherwise (the
backend not ahead, `:784-786`) it reads `S`. Both come out of the restart history's tie at the full history, once the
synced mark is the history's length (the contract's post gives it on all three paths).

* `brH_realloc`: the restart history's invariant allocated at a state `S` whose crash image the full history reads,
  the synced mark at the history's length.
* `brH_bootFix`: the move. From the invariant at `S` (its token), code's view, the synced mark at `|Hs|`, the
  vacancy armed and `notCrashed`: raft's state moves to the `S'` the full history's tie names (`S' = S` at its
  `crashImageR` disjunct; `raftBootFix S …` by `raftBootFix.law` at its `bootFixOf` disjunct), and the invariant is
  re-allocated at `S'` with the mark at `|Hs|` (the shorter prefixes, still tied to `S`, are no longer a crash's to
  keep).

Defs tier: lemmas over raft's boot law as a hypothesis (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BrHist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section move
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable [CrashGS GF]

/-- The prefixes' crash facts from a mark on hold from any later mark within the history. -/
theorem walOkFrom_mono {m0 m1 : Nat} {Hs : WalHist} (h01 : m0 ≤ m1)
    (h : Perennial.EtcdGrove.Robust.walOkFrom m0 Hs) : Perennial.EtcdGrove.Robust.walOkFrom m1 Hs :=
  fun j hj hjl => h j (Nat.le_trans h01 hj) hjl

/-- **The restart history's invariant at the full history**: its history `Hs` read as `σ`, whose crash image is `S`'s,
synced to its end. Out: a fresh invariant at `S` (mark `|Hs|`), its token and code's view. -/
theorem brH_realloc (cl : Cluster) (S : RaftState) (h : WalH GF) (Hs : WalHist) (m0 : Nat) (σ : StorContents)
    (E : CoPset) (hσ : walRead Hs = some σ) (hm0 : m0 ≤ Hs.length)
    (hok : Perennial.EtcdGrove.Robust.walOkFrom m0 Hs) :
    ⊢ walHistH h Hs true -∗
      (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc Hs.length) -∗
      wal.crashImageR cl S σ ={E}=∗
      ∃ γH γtk : GName, brHInv cl S h γH γtk ∗ token γtk ∗ brHView γH Hs Hs.length := by
  iintro HH #Hsy #Hci
  imod token_alloc (GF := GF) with ⟨%γtk, Htk⟩
  imod brHView_alloc (GF := GF) Hs Hs.length with ⟨%γH, Hv1, Hv2⟩
  ihave Hal := inv_alloc brHN E iprop(brHBody cl S h γH ∨
    (token γtk ∗ ∃ (Hs Hs' : WalHist) (m0 m0' : Nat), brHView γH Hs m0 ∗ brHView γH Hs' m0'))
  imod Hal $$ [HH Hv1] with #Hi
  · inext
    ileft
    unfold brHBody
    iexists Hs, Hs.length
    iframe HH Hv1 Hsy
    isplitr
    · ipureintro; exact ⟨Nat.le_refl _, walOkFrom_mono hm0 hok⟩
    iintro %j %hj
    have hj' : j = Hs.length := Nat.le_antisymm hj.2 hj.1
    subst hj'
    iexists σ
    isplitr
    · ipureintro; rw [List.take_length]; exact hσ
    ileft; iexact Hci
  imodintro
  iexists γH, γtk
  iframe Htk Hv2
  unfold brHInv
  iexact Hi

/-- **Raft's boot-fix move over the restart history** (#92 (C)): from the invariant at raft's state `S` and its token,
code's view `(Hs, m0)`, the synced mark at `|Hs|` (the contract's post), a later credit, the vacancy armed and
`notCrashed`: raft's state moves to the state `S'` the full history's tie names, whose crash image the history's read
`σ` is, and the invariant is re-allocated at `S'` (fresh names) with code's view at `(Hs, |Hs|)`. -/
theorem brH_bootFix (hBF : raftBootFix.law (GF := GF)) (cl : Cluster) (id : w64) (x : CrashNames) (S : RaftState)
    (h : WalH GF) (γH γtk : GName) (Hs : WalHist) (m0 : Nat) (σ : StorContents) (E : CoPset)
    (hE : (↑brHN : CoPset) ⊆ E) (hN : (↑srvClusterN : CoPset) ⊆ E) (hσ : walRead Hs = some σ) :
    ⊢ brHInv cl S h γH γtk -∗ token γtk -∗ brHView γH Hs m0 -∗
      (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc Hs.length) -∗
      £ 1 -∗ notCrashed -∗ isCluster (GF := GF) cl srvClusterN -∗ nodeVacantA cl id x -∗ raftState cl id S ={E}=∗
      notCrashed ∗ nodeVacantA cl id x ∗
        ∃ (S' : RaftState) (γH' γtk' : GName), brHInv cl S' h γH' γtk' ∗ token γtk' ∗ brHView γH' Hs Hs.length ∗
          raftState cl id S' ∗ wal.crashImageR cl S' σ := by
  iintro #Hinv Htk Hv #Hsy Hlc Hnc #Hcl Hvac HrS
  iunfold brHInv at Hinv
  imod inv_acc hE $$ Hinv with ⟨Hb, Hclose⟩
  imod lc_fupd_elim_later (E := E \ ↑brHN) $$ Hlc Hb with Hb
  icases Hb with (Hb | ⟨Htk', -⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htk Htk'
  iunfold brHBody at Hb
  icases Hb with ⟨%Hs', %m0', HH, Hv', #Hsy0, %hp, Htie⟩
  icases brHView_agreeK γH Hs Hs' m0 m0' $$ [Hv Hv'] with ⟨%he, Hv, Hv'⟩
  · iframe Hv Hv'
  obtain ⟨e1, e2⟩ := he
  subst e1 e2
  imod Hclose $$ [Htk Hv Hv'] with -
  · inext; iright; iframe Htk; iexists Hs, Hs, m0, m0; iframe Hv Hv'
  obtain ⟨hm0, hok⟩ := hp
  ihave Ht := Htie $$ %Hs.length %(And.intro hm0 (Nat.le_refl Hs.length))
  icases Ht with ⟨%σ0, %hr, Ht⟩
  rw [List.take_length, hσ] at hr
  cases hr
  icases Ht with (#Hci | Hbf)
  · imod brH_realloc cl S h Hs m0 σ E hσ hm0 hok $$ HH Hsy Hci with ⟨%γH', %γtk', #Hi', Htk', Hv2⟩
    imodintro
    iframe Hnc Hvac
    iexists S, γH', γtk'
    iframe Hi' Htk' Hv2 HrS Hci
  · unfold bootFixOf
    icases Hbf with ⟨%l, %ci, %e, %rt, %c, %hb, #Hl, #Hct, #Hci⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hb
    imod hBF cl srvClusterN id x S l ci e rt c E hN h0 h1 h2 h3 h4 h5 h6 $$ Hnc Hcl Hvac Hl Hct HrS
      with ⟨Hnc, Hvac, HrS⟩
    imod brH_realloc cl (raftBootFix S ci e.term rt) h Hs m0 σ E hσ hm0 hok $$ HH Hsy Hci
      with ⟨%γH', %γtk', #Hi', Htk', Hv2⟩
    imodintro
    iframe Hnc Hvac
    iexists raftBootFix S ci e.term rt, γH', γtk'
    iframe Hi' Htk' Hv2 HrS Hci

end move

end Robust
end etcd_dist
end EtcdGrove
end Perennial
