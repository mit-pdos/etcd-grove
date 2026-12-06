/- Lean-first (no Rocq counterpart).

# An etcd member machine's crash law (etcd-dist D6, task T7; `notes/etcd-dist-d6.md`, "T7")

The assembly of T2 (`rnDurK_crash`), T5 (`walFilesC_crash`), T6 (`snapDir_crash.law`) and A1 (`dbCrash`)
into `memberGen_crash.law` (`MemberGen.lean`). This file holds, so far, item 2 of the plan: **the two
premises T6's law takes of T7**, proved from what Go's `TouchDirAll` does (it syncs the parent of the
directory it makes, `fileutil.go:49-85`, F-N2, so the entries naming `member` and `snap` are committed):

* `osSpineDur j cs J`, `osPathDur R p J` (persistent): **a durable path**, `osPathS` with each component's
  claim held at a discarded fraction (so it is never written again: Go never writes those names after
  `TouchDirAll`) and its name's crash promise `nameCrash h j c (· = some (.dir J))` (`backend/FileDur.lean`).
  Made from roots (`osPathDur_root`) and `TouchDirAll`'s post (`osPathDur_child`: the claim with
  `h.next ≤ n` and `osCommitLb n`).
* `osPathDur_lookup`: after a crash, **the crashed tree resolves the path to the same directory**
  (`lookupH R V' p = some (.dir J)`): T6's premise `hJ`.
* `osPathDur_agree`: every spine of the path at the same roots ends at `J`; so `snapDirKeptR` (T6's
  `snapDirKept` at the law's own roots `R`) holds (`snapDirKeptR_of`). (D-T7-1, applied 2026-11-25 on
  `etcd-safe-t10`: T6's `snapDirKept` is now stated at `R`; its callers get `R0 = R` from `crashRest_roots`,
  moved to `SnapDirCrash.lean`.)

And, for the assembly's `Keep` (decision D-T7-3 of the plan): `rnTakenK_stop`, T2's crash law's second case
(the stop took the records) is refuted by the stop's token, which the member's run keeps (it never stops its
server).

**Ported to `lean` (2026-12-01, `notes/etcd-crash-t7.md`)** from the row-3 branch (`8c61990f29`), with A1 the
backend's proved crash laws (`backend/CrashLaws.lean`: `dbCrashKeep`, `dbCrash`, bbolt's crash proof) in place
of C-I1's axioms: `dbCrash`'s premise is `Q → bbolt.BoltCrashDb` and its name premise `bbolt.DbNamed` (from
`memberDbNamed.law`, retired by K-2); its `fileHoldsMDurC` gives B1's `fileHoldsM` (`fileHoldsMDurC_dur`, `fileHoldsMDur_holds`).
The restart image's file row is row 3's (`srvFilesCH` with `walDanglingValid`, from `memberDur_crash`).

**K-2 (2026-12-03):** the crash law's proof (`memberGen_crash_law_holds`) moved to `MemberBoot.lean`, restated
over T10's `bkImage.memberBackend.law` (which takes `dbCrash` inside) at the open keep; `memberImage.law` (B1, with
B2/B3's bounds false in some runs), `memberDbNamed.law`, `memberImageRows` and `crashImage_of` went with it: the
backend's open record left `memberKeepR` (it is the running backend's commit invariant's).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberGen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrash
public import Proof.go_etcd_io.etcd.pkg.v3.idutil.PfxCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsHGen
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.FileDur
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CrashLaws
public import GooseLang.Ext.Fs.TreeSharedCrash
public import GooseLang.Ext.Fs.TreeSharedCoh
public import GooseLang.Ext.Fs.TreeStepLemmas
public import GooseLang.Ext.Fs.TreeLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.BootCrashRes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace memberCrash

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ## Durable paths -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **The crash kept the directory of `sd`** at the roots `R` (persistent): T6's `snapDirKeptF`
(`SnapDirCrash.lean`), since D-T7-1's restatement (2026-11-25) at the law's own roots: the same body. -/
def snapDirKeptR (R : Roots) (V' : Hist) (sd : GoString) : IProp GF :=
  iprop(□ ∀ (dq : DFrac) (j : Ino), osPathS R sd dq j -∗ ⌜lookupH R V' sd = some (.dir j)⌝)

instance snapDirKeptR_persistent (R : Roots) (V' : Hist) (sd : GoString) :
    Persistent (snapDirKeptR (GF := GF) R V' sd) := by
  unfold snapDirKeptR; infer_instance

end defs

/-! ## Laws -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF]

/-- A durable spine and any spine of the same components from the same directory end at the same
directory (the claims' fragments agree). -/
theorem osSpineDur_agree (L : GooseLocalGS GF) (cs : List GoString) (j J j' : Ino) (dq : DFrac) :
    ⊢ osSpineDur (hG := ⟨G, L⟩) j cs J -∗ osSpine (L := L) j cs dq j' -∗ ⌜j' = J⌝ := by
  induction cs generalizing j with
  | nil =>
    rw [osSpineDur_nil (hG := ⟨G, L⟩), osSpine_nil]
    iintro %h1 %h2
    ipureintro; exact h2.symm.trans h1
  | cons c cs ih =>
    rw [osSpineDur_cons (hG := ⟨G, L⟩), osSpine_cons]
    iintro ⟨%h1, %J1, Hn1, %hJ1, -, Hs1⟩ ⟨%h2, %J2, Hn2, %hJ2, Hs2⟩
    icases osNames_agree (L := L) _ _ _ _ _ _ $$ Hn1 Hn2 with %he
    subst he
    have hJ : J1 = J2 := by rw [hJ1] at hJ2; cases hJ2; rfl
    subst hJ
    iapply ih J1 $$ Hs1 Hs2

/-- **Every spine of a durable path at its roots ends at its directory.** -/
theorem osPathDur_agree (L : GooseLocalGS GF) (R : Roots) (p : GoString) (J j : Ino) (dq : DFrac) :
    ⊢ osPathDur (hG := ⟨G, L⟩) R p J -∗ osPathS (L := L) R p dq j -∗ ⌜j = J⌝ := by
  unfold osPathDur osPathS
  iintro ⟨%r, %j0, %cs, %hp, Hs⟩ ⟨%r', %j0', %cs', %hp', Hs'⟩
  obtain ⟨hR, hm, hcs, rfl⟩ := hp
  obtain ⟨-, hm', hcs', hpe⟩ := hp'
  obtain ⟨he, rfl⟩ := root_split_unique hR hm hm' hcs hcs' hpe
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  iapply osSpineDur_agree L cs j0 J j dq $$ Hs Hs'

/-- **After a crash, a durable spine is a walk of the crashed tree.** -/
theorem osSpineDur_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V' : Hist) (R : Roots) (E : CoPset) (hE : ↑osShN ⊆ E) (cs : List GoString)
    (j J : Ino) :
    ⊢ osSharedInv (L := L) R -∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      osSpineDur (hG := ⟨G, L⟩) j cs J ={E}=∗
      ⌜walk V'.now (.dir j) cs = some (.dir J)⌝ ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' := by
  induction cs generalizing j with
  | nil =>
    rw [osSpineDur_nil (hG := ⟨G, L⟩)]
    iintro #Hsi Hr %h
    subst h
    imodintro; iframe Hr; ipureintro; rfl
  | cons c cs ih =>
    rw [osSpineDur_cons (hG := ⟨G, L⟩)]
    iintro #Hsi Hr ⟨%h, %J1, #Hn, %hJ1, #Hc, #Hs⟩
    imod nameCrash_crash Q L L' D tt V' R j c DFrac.discard h (· = some (.dir J1)) E hE $$
      Hsi Hr Hn Hc with ⟨%he, Hr, -⟩
    imod ih J1 $$ Hsi Hr Hs with ⟨%hw, Hr⟩
    imodintro
    iframe Hr
    ipureintro
    simp only [walk, he]
    exact hw

/-- **After a crash, the crashed tree resolves a durable path to its directory** (T6's premise
`lookupH R V' sd = some (.dir J)`). -/
theorem osPathDur_lookup (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V' : Hist) (R : Roots) (E : CoPset) (hE : ↑osShN ⊆ E) (p : GoString) (J : Ino) :
    ⊢ osSharedInv (L := L) R -∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗
      osPathDur (hG := ⟨G, L⟩) R p J ={E}=∗
      ⌜lookupH R V' p = some (.dir J)⌝ ∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' := by
  unfold osPathDur
  iintro #Hsi Hr ⟨%r, %j0, %cs, %hp, #Hs⟩
  obtain ⟨hR, hm, hcs, rfl⟩ := hp
  imod osSpineDur_crash Q L L' D tt V' R E hE cs j0 J $$ Hsi Hr Hs with ⟨%hw, Hr⟩
  imodintro
  iframe Hr
  ipureintro
  unfold lookupH
  rw [lookup_joinPath (st := Hist.st R V') hR hm hcs, histSt_tree]
  exact hw

/-- **T6's `snapDirKept` at the law's roots** (`snapDirKeptR`), from the durable path of `sd` and what the
crashed tree resolves it to. -/
theorem snapDirKeptR_of (L : GooseLocalGS GF) (R : Roots) (V' : Hist) (sd : GoString) (J : Ino)
    (hJ : lookupH R V' sd = some (.dir J)) :
    ⊢ osPathDur (hG := ⟨G, L⟩) R sd J -∗ snapDirKeptR (hG := ⟨G, L⟩) R V' sd := by
  unfold snapDirKeptR
  iintro #Hd
  imodintro
  iintro %dq %j Hp
  icases osPathDur_agree L R sd J j dq $$ Hd Hp with %hj
  ipureintro; rw [hj]; exact hJ

/-! ### Making durable paths -/

/-- A root is a durable path to its directory. -/
theorem osPathDur_root (L : GooseLocalGS GF) (R : Roots) (r : GoString) (j0 : Ino) (hr : (r, j0) ∈ R)
    (E : CoPset) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R ={E}=∗ osPathDur (hG := ⟨G, L⟩) R r j0 := by
  iintro #Hsi
  imod osSharedInv_rootsOk (L := L) R hE $$ Hsi with %hR
  imodintro
  unfold osPathDur
  iexists r, j0, []
  rw [osSpineDur_nil (hG := ⟨G, L⟩)]
  isplitl [] <;> ipureintro
  · exact ⟨hR, hr, by simp, by simp [joinPath]⟩
  · rfl

/-- A durable spine extended by a durable component. -/
theorem osSpineDur_snoc (L : GooseLocalGS GF) (cs : List GoString) (j j' : Ino) (b : GoString)
    (h : NamesH) (J : Ino) (hJ : h.cur !! b = some (.dir J)) :
    ⊢ osSpineDur (hG := ⟨G, L⟩) j cs j' -∗ osNames (L := L) j' (.only [b]) DFrac.discard h -∗
      nameCrash (hG := ⟨G, L⟩) h j' b (· = some (.dir J)) -∗
      osSpineDur (hG := ⟨G, L⟩) j (cs ++ [b]) J := by
  induction cs generalizing j with
  | nil =>
    rw [osSpineDur_nil (hG := ⟨G, L⟩), List.nil_append, osSpineDur_cons (hG := ⟨G, L⟩)]
    iintro %hj Hn Hc
    subst hj
    iexists h, J
    rw [osSpineDur_nil (hG := ⟨G, L⟩)]
    iframe Hn Hc
    isplit <;> ipureintro
    · exact hJ
    · rfl
  | cons c cs ih =>
    rw [osSpineDur_cons (hG := ⟨G, L⟩), List.cons_append, osSpineDur_cons (hG := ⟨G, L⟩)]
    iintro ⟨%h1, %J1, Hn1, %hJ1, Hc1, Hs⟩ Hn Hc
    iexists h1, J1
    iframe Hn1 Hc1
    isplitl []
    · ipureintro; exact hJ1
    iapply ih J1 $$ Hs Hn Hc

/-- **A durable path extended by a directory `TouchDirAll` made** (its post: the claim on `b` naming `J`,
every entry writing `b` below `n`, `osCommitLb n`), the claim's fraction discarded. -/
theorem osPathDur_child (L : GooseLocalGS GF) (R : Roots) (d b : GoString) (j J : Ino) (h : NamesH)
    (n : Nat) (hb : NameOk b) (hJ : h.cur !! b = some (.dir J)) (hn : h.next ≤ n) (E : CoPset)
    (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R -∗ osPathDur (hG := ⟨G, L⟩) R d j -∗
      osNames (L := L) j (.only [b]) DFrac.discard h -∗ osCommitLb (L := L) n ={E}=∗
      osPathDur (hG := ⟨G, L⟩) R (child d b) J := by
  iintro #Hsi #Hd Hn #Hlb
  imod osNames_histCoh (L := L) R j (.only [b]) DFrac.discard h hE $$ Hsi Hn with ⟨Hn, %hcoh⟩
  have hc : CrashLeaves h j b (· = some (.dir J)) n :=
    crashLeaves_mono (crashLeaves_of_coh hcoh (by simp [NameSet.Mem])
      (fun xe hxe => Nat.lt_of_lt_of_le (hcoh.1 xe hxe) hn))
      (fun v hv => by rw [hv, hJ])
  imodintro
  unfold osPathDur
  icases Hd with ⟨%r, %j0, %cs, %hp, Hs⟩
  obtain ⟨hR, hm, hcs, rfl⟩ := hp
  iexists r, j0, cs ++ [b]
  isplitl []
  · ipureintro
    refine ⟨hR, hm, ?_, (joinPath_snoc r cs b).symm⟩
    intro c hc'
    simp only [List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc' | rfl
    · exact hcs c hc'
    · exact hb
  iapply osSpineDur_snoc L cs j0 j b h J hJ $$ Hs Hn
  unfold nameCrash
  iexists n
  iframe Hlb
  ipureintro; exact hc

end laws

/-! ## The stop excluded (D-T7-3) -/

section stop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver in
/-- **A run that keeps the stop's token was not stopped**: the stop's mark (`rnTakenK`, the second case of
T2's crash law `rnDurK_crash.law`) contradicts the invariant once the stop's token is held elsewhere. -/
theorem rnTakenK_stop (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (E : CoPset)
    (hE : ↑rnDurKN ⊆ E) :
    letI := srvStor (GF := GF) γn;
    ⊢ rnDurInvK γn id νk h -∗ rnTakenK νk -∗ token νk.ν.stop ={E}=∗ False := by
  iintro #Hinv Htk Hst
  iunfold rnDurInvK at Hinv; icases Hinv with ⟨-, #Hinv⟩
  iinv Hinv with Hi Hclose
  -- (no credit: the contradiction is pure, under the later)
  ihave Hf : iprop(▷ ⌜False⌝) $$ [Hi Htk Hst]
  · inext
    icases Hi with (Hb | ⟨Hst', -, -, -⟩)
    · iunfold rnDurBodyK at Hb
      icases Hb with ⟨%vk, %σ, %Hs, %n, -, -, Htn, -⟩
      iunfold rnTakenK at Htk
      ihave %Hbad := dghostVar_valid_2 νk.tkn _ _ _ _ $$ Htn Htk
      exfalso; have h1 := DFrac.valid_own_op Hbad.1; exact absurd h1 (by decide)
    · iexfalso; iapply token_exclusive $$ Hst Hst'
  icases Hf with >%hF
  exact hF.elim

end stop

/-! ## Raft's durable state and the WAL's files across the crash (T2 + T5)

The resources of each generation are named by definitions over one `HeapGS` (`srvDurKeep`,
`memberWalCrash`, `memberDurOut`): a statement over two generations `L`, `L'` has both, and the
global ghost state `G`, as local instances, and the instances Lean finds for a predicate written in it
directly (`nodeCrashTok`'s `InvGS`, through `L'`) are not those of the law it is passed to. -/

section durDefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **The WAL's crash view** (`walInv_crash`'s outputs T5's `walHistH_crash` takes, but the call
permission): the crash view from the WAL names `h.W` to `W'`, `W'`'s lock token. -/
def memberWalCrashW (h : WalH GF) (W' : WalFs.WalGS GF) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop(WalFs.walCrashWal h.W W' ∗ WalFs.walUnlockedTok (W := W'))

/-- **The WAL's crash at the new generation** (all of `walHistH_crash`'s inputs but the history):
`memberWalCrashW` and the WAL directory's call permission's half at the generation. -/
def memberWalCrash (h : WalH GF) (W' : WalFs.WalGS GF) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop(memberWalCrashW h W' ∗ Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half)

/-- **Raft's durable state after the crash** (T2's outputs): the id's state `S` and vacancy, records
`σ` that hold it and meet I1-I4, their snapshot's certificates, a committed log `l` they agree with. -/
def memberDurOut (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (S : RaftState) (σ : StorContents)
    (l : List LogEntry) : IProp GF :=
  iprop(raftState γn.cl id S ∗ nodeVacant γn.cl id ∗
    ⌜StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ⌝ ∗
    walSnapCert γn.cl σ ∗ walSnapDur νk.sd σ ∗ isCommittedLogLb γn.cl l)

/-- The cluster's persistent facts (`memberGen`'s first row) at the generation. -/
def memberClusterFacts (C : etcd_dist.MemberCl) : IProp GF :=
  etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen

instance memberClusterFacts_persistent (C : etcd_dist.MemberCl) : Persistent (memberClusterFacts (GF := GF) C) := by
  unfold memberClusterFacts; infer_instance

end durDefs

section dur
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} {G : GooseGlobalGS HasLC.hasLC GF}
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **Raft's durable state is the same at any generation** (it names only global ghost state). -/
theorem memberDurOut_gen (L L' : GooseLocalGS GF) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (S : RaftState) (σ : StorContents) (l : List LogEntry) :
    memberDurOut (hG := ⟨G, etcd_dist.atCtx L⟩) γn id νk S σ l ⊣⊢
      memberDurOut (hG := ⟨G, etcd_dist.atCtx L'⟩) γn id νk S σ l := .rfl

/-- **The member's durable raft state and its WAL's files after a crash** (the T2 and T5 part of the
assembly): from the old generation `L`'s `srvDurKeep`, the cluster, a later credit, `crashed`, and
the WAL's crash at the new generation `L'` (`memberWalCrash`, from `walInv_crash`; both at the
statement's Go context, `atCtx`): raft's durable state `memberDurOut` and the new generation's WAL files
holding its records (B4R-W3, 2026-12-06: kept, `walFilesK` at the first incarnation `0`, nothing purged and synced
to their end, with the code-held part `walFilesH`; until then `walFilesC`). T2's callback runs `walHistH_crashRT` at
the new generation (`walHistH_gen`; `walHistH`'s `pur = 0`, the server never purges); T2's stop case is refuted by the
stop's token (`rnTakenK_stop`). -/
theorem memberDur_crash (L L' : GooseLocalGS GF) (γn : SrvRaft) (id cid : w64) (νk : WalNamesK GF)
    (h : WalH GF) (W' : WalFs.WalGS GF) (hmd : h.md = walMetaEnc id cid) (E : CoPset)
    (hE : ↑rnDurKN ⊆ E) (hE' : ↑srvClusterN ⊆ E \ ↑rnDurKN) :
    ⊢ srvDurKeep (hG := ⟨G, etcd_dist.atCtx L⟩) γn id νk h -∗
      isCluster γn.cl srvClusterN -∗ £ 1 -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      memberWalCrash (hG := ⟨G, etcd_dist.atCtx L'⟩) h W' ={E}=∗
      ∃ (S : RaftState) (σ : StorContents) (l : List LogEntry) (Hc : WalHist),
        walFilesK { h.toWalA with W := W' } id cid 0 σ Hc false ∗
        walFilesH (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' } ∗
        walDanglingValid (hG := ⟨G, etcd_dist.atCtx L⟩) γn.cl (γn.snapLoc id) Hc ∗
        memberDurOut (hG := ⟨G, etcd_dist.atCtx L⟩) γn id νk S σ l := by
  iintro Hk #Hcl Hlc1 Hcr Hw
  iunfold srvDurKeep at Hk
  icases Hk with ⟨#Hinv, Htk, Hx, Hst⟩
  imod rnDurK_crash_law_holds (hG := ⟨G, etcd_dist.atCtx L⟩) γn id νk h E
    (fun Hc σ => iprop(walFilesK { h.toWalA with W := W' } id cid 0 σ Hc false ∗
      walFilesH (hG := ⟨G, etcd_dist.atCtx L'⟩) { h.toWalA with W := W' })) hE hE' $$
    Hinv Hcl Hlc1 Hcr Htk Hx [Hw] with (⟨%S, %σ, %l, %Hc, ⟨Hf, Hfh⟩, HrS, Hvac, %hp, #Hsc, #Hsd, Hdg, #Hl⟩ | Htaken)
  · iintro %Hs %n Hr Hsy
    ihave Hr := (walHistH_gen (G := G) L L' h Hs true).1 $$ Hr
    iunfold memberWalCrash at Hw
    icases Hw with ⟨Hw, Hc⟩
    iunfold memberWalCrashW at Hw
    icases Hw with ⟨Hcw, Hu⟩
    icases walHistH_crashRT (hG := ⟨G, etcd_dist.atCtx L'⟩) h W' Hs n id cid hmd $$
      [Hcw Hr Hsy] with ⟨Hr, %j, %hj, Hf⟩
    · iframe Hcw Hr Hsy
    ihave Hr := (walHistH_gen (G := G) L L' h Hs true).2 $$ Hr
    imodintro
    iframe Hr
    iexists j
    isplitr
    · ipureintro; exact hj
    iintro %σ' %hr
    isplitl [Hf]
    · iapply Hf
      ipureintro; exact hr
    iunfold walFilesH
    isplitl [Hu]
    · iexact Hu
    · iexact Hc
  · imodintro
    iexists S, σ, l, Hc
    iframe Hf Hfh Hdg
    iunfold memberDurOut
    iframe HrS Hvac Hsc Hsd Hl
    ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  · imod rnTakenK_stop (hG := ⟨G, etcd_dist.atCtx L⟩) γn id νk h E hE $$ Hinv Htaken Hst with %hF
    exact hF.elim

/-- **The WAL area's crash** (`walInv_crash` at the member's WAL; the files `D` taken before it, none in
the area's directories): from `srvWalKeep` at the old generation `L`, its `crashed` and the crash rest
(whose premise `Q` gives W1, `hQ`), a new generation `W'` of the WAL's names with the crash view and
its lock token (`memberWalCrashW`, at `L'`), the crashed tree well formed, and the crash rest with the
area's files taken. (The new generation's area resources, `walStart` and its boot files, are dropped:
`memberGen`'s restart case holds only the files, `srvFilesC`; the restarted server's WAL area is
`bootstrap`'s crash contract's.) -/
theorem memberWal_crash (L L' : GooseLocalGS GF) (h : WalH GF) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (D : List Fs.Ino)
    (hD : ∀ i ∈ D, ¬ WalFs.InAreaDir V'.now h.jr i) (E : CoPset)
    (hE : ↑WalFs.walN ⊆ E) (hE' : ↑Fs.osShN ⊆ E) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ srvWalKeep (hG := ⟨G, etcd_dist.atCtx L⟩) h -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
        D false V' ={E}=∗
      ∃ (W' : WalFs.WalGS GF) (D' : List Fs.Ino),
        memberWalCrashW (hG := ⟨G, etcd_dist.atCtx L'⟩) h W' ∗
        ⌜W'.roots = h.R ∧ Fs.TreeWf h.R V'.now ∧ ∀ i ∈ D', WalFs.InAreaDir V'.now h.jr i⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := etcd_dist.atCtx L)) (Fs.gooseOsGS (L := etcd_dist.atCtx L'))
          (D' ++ D) false V' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hk Hcr Hrest
  iunfold srvWalKeep at Hk
  icases Hk with ⟨#Hok, Hct⟩
  iunfold WalFs.walAreaOk at Hok
  icases Hok with ⟨#Hinv, -, #Hsh, -⟩
  imod WalFs.walInv_crash walCodec walCodec_ok walSrvMr Q hQ ⟨G.gooseAllG⟩ (etcd_dist.atCtx L)
    (etcd_dist.atCtx L') h.W h.R h.jr h.r V' D hD E hE hE' $$
    Hinv Hcr Hct Hsh Hrest with ⟨%W', %s', %D', Hcw, %hp, -, -, Hu, -, -, Hrest⟩
  imodintro
  iexists W', D'
  iframe Hrest
  isplitl [Hcw Hu]
  · iunfold memberWalCrashW
    iframe Hcw Hu
  · ipureintro; exact ⟨hp.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩

/-- **The cluster's facts are the same at any generation** (persistent ghost and invariant facts). -/
theorem memberClusterFacts_gen (L L' : GooseLocalGS GF) (C : etcd_dist.MemberCl) :
    memberClusterFacts (hG := ⟨G, etcd_dist.atCtx L⟩) C ⊣⊢
      memberClusterFacts (hG := ⟨G, etcd_dist.atCtx L'⟩) C := .rfl

/-- **A restart's facts carry over to another generation but one** (B6, found 2026-11-25): the
lease configuration (sealed, generation-named) holds at every generation at the lease mode `none`, and
every other row is ghost-only, except **`idPfxInv`**, which is heap-level: its invariant holds
persistent points-to facts of the prefix's generators (`structFieldRef … ↦□`) on the old machine's heap,
which no later generation has. So the new generation's `idPfxInv` (at the old incarnation's names
`ρo.ids.gen`, whose map authorities the old invariant keeps) is an input here. -/
theorem memberRestartFacts_gen (L L' : GooseLocalGS GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) :
    etcdstart.memberRestartFacts (hG := ⟨G, etcd_dist.atCtx L⟩) γ ρ id ∗
      idPfxInv (hG := ⟨G, etcd_dist.atCtx L'⟩) ρ.ids.gen ρ.ids.pfx ⊢
      etcdstart.memberRestartFacts (hG := ⟨G, etcd_dist.atCtx L'⟩) γ ρ id := by
  unfold etcdstart.memberRestartFacts
  iintro ⟨⟨%hp, %hns, #H1, #H2, -, #H4, #H5, #H6, #H7, %x, #H8⟩, #H3⟩
  isplitr
  · ipureintro
    obtain ⟨a, b, c, d, e, g⟩ := hp
    refine ⟨a, b, c, d, e, ?_⟩
    rw [lease.runCfg_lm (hG := ⟨G, etcd_dist.atCtx L⟩) g]
    exact lease.runCfg_none (hG := ⟨G, etcd_dist.atCtx L'⟩)
  isplitr; · ipureintro; exact hns
  isplitr; · iexact H1
  isplitr; · iexact H2
  isplitr; · iexact H3
  isplitr; · iexact H4
  isplitr; · iexact H5
  isplitr; · iexact H6
  isplitr; · iexact H7
  iexists x; iexact H8

end dur

/-! ## The snapshot directory's claims at the new generation (D-T7-4)

`snapDir_crash.law` takes, at the new generation, `snap.snapDirOwn` and one fresh claim per index
(`snapSlot`). Both come from the new generation's whole claim on the snapshot directory `J`
(`osShared`'s, `crashRest_treeS'`): split along `snap.snapDirNames` (`WalFs.osNames_split_only`), the
index names' claims turned into slots by induction over the index list, each slot taking half of what the
previous one left of the path's and the call permission's shares. Nothing unfolds `snap.allW64` (a
choice) and no step searches the context while a `[∗list]` over it is there (CLAUDE.md, "Large
contexts"). -/

section slots
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Slots from the index names' claims** (by induction over the indices `l`; the path's and the call
permission's shares halved at each index, the rest returned). -/
theorem snapSlots_of (R : Roots) (sd : GoString) (J : Ino) (V : Hist)
    (hfit : ∀ i, PathFits (snap.snapDBPath sd i)) : ∀ (l : List w64) (q qc : Qp),
    ⊢ osInv (GF := GF) -∗ osSharedInv R -∗ osPathS R sd (DFrac.own q) J -∗
      osCallPerm (callKey R sd) qc -∗
      ([∗list] i ∈ l, osNames J (.only [snap.snapDBName i]) (DFrac.own 1)
        (namesOf V J (.only [snap.snapDBName i]))) -∗
      ([∗list] i ∈ l, snapCrash.snapSlotF sd J V i) ∗
      ∃ (q' qc' : Qp), osPathS R sd (DFrac.own q') J ∗ osCallPerm (callKey R sd) qc'
  | [], q, qc => by
    iintro #Hinv #Hsh Hp Hc -
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iexists q, qc
    isplitl [Hp]
    · iexact Hp
    · iexact Hc
  | i :: l, q, qc => by
    iintro #Hinv #Hsh Hp Hc Hl
    icases (BigSepL.bigSepL_cons).1 $$ Hl with ⟨Hi, Hl⟩
    rw [← Qp.half_add_half q, ← Qp.half_add_half qc]
    icases (osPathS_frac R sd q.half q.half J).1 $$ Hp with ⟨Hp1, Hp2⟩
    icases (osCallPerm_split (callKey R sd) qc.half qc.half).1 $$ Hc with ⟨Hc1, Hc2⟩
    icases snapSlots_of R sd J V hfit l q.half qc.half $$ Hinv Hsh Hp2 Hc2 Hl with ⟨Hl, Hrest⟩
    isplitl [Hi Hp1 Hc1 Hl]
    · iapply BigSepL.bigSepL_cons.2
      isplitl [Hi Hp1 Hc1]
      · unfold snapCrash.snapSlotF
        iexists R, DFrac.own q.half, qc.half
        isplitr; · iexact Hinv
        isplitr; · iexact Hsh
        isplitl [Hp1]; · iexact Hp1
        isplitl [Hc1]; · iexact Hc1
        isplitl [Hi]; · iexact Hi
        ipureintro; exact hfit i
      · iexact Hl
    · iexact Hrest

/-- **The new generation's claim on the snapshot directory, carved** (D-T7-4): its whole claim on `J`
(with a share of `sd`'s path and of its call permission) gives every index's slot (`snapSlotF`, what
`snapDir_crash.law`'s `snapSlot` is at the program's instances), the claim on the backend file's name
`db` (the backend's, B1), and the claim on the rest with shares of the path and the call permission
(`snap.snapDirOwn`'s body). -/
theorem snapDir_split (R : Roots) (sd : GoString) (J : Ino) (V : Hist) (q qc : Qp) (E : CoPset)
    (hE : ↑osShN ⊆ E) (hfit : ∀ i, PathFits (snap.snapDBPath sd i)) :
    ⊢ osInv (GF := GF) -∗ osSharedInv R -∗ osPathS R sd (DFrac.own q) J -∗
      osCallPerm (callKey R sd) qc -∗
      osNames J (.except []) (DFrac.own 1) (namesOf V J (.except [])) ={E}=∗
      ([∗list] i ∈ snap.allW64, snapCrash.snapSlotF sd J V i) ∗
      osNames J (.only [go!"db"]) (DFrac.own 1) (namesOf V J (.only [go!"db"])) ∗
      ∃ (q' qc' : Qp), osPathS R sd (DFrac.own q') J ∗ osCallPerm (callKey R sd) qc' ∗
        osNames J (.except snap.snapDirNames) (DFrac.own 1) (namesOf V J (.except snap.snapDirNames)) := by
  iintro #Hinv #Hsh Hp Hc Hn
  imod WalFs.osNames_split_only _ R V J E hE snap.snapDirNames [] bootSnap.snapNames_nodup
    (fun _ _ h => by simp at h) $$ Hsh Hn with ⟨Hr, Hl⟩
  rw [List.nil_append]
  unfold snap.snapDirNames
  icases (BigSepL.bigSepL_cons).1 $$ Hl with ⟨Hdb, Hl⟩
  rw [BigSepL.bigSepL_map]
  icases snapSlots_of R sd J V hfit snap.allW64 q qc $$ Hinv Hsh Hp Hc Hl with ⟨Hs, Hrest⟩
  imodintro
  isplitl [Hs]
  · iexact Hs
  isplitl [Hdb]
  · iexact Hdb
  icases Hrest with ⟨%q', %qc', Hp, Hc⟩
  iexists q', qc'
  isplitl [Hp]; · iexact Hp
  isplitl [Hc]; · iexact Hc
  iexact Hr

end slots

/-! ## The snapshot directory's geometry after the crash (T7, session 5)

The member's snapshot directory `J` is `snap` in `member` in the data directory (a root `jd`): the keep holds that
spine durably (`osSpineDur jd [member, snap] J`), so the crashed tree has it (`walk_two`). Then (pure) no file of
`J` is in the WAL area's directories (`notInArea`: `J`'s parent is no root, the area `jr` is one), and the three
directories are distinct members of the tree (`spineDirs`); at the new generation their whole claims give the
path's spine at the fraction `1` and `J`'s whole claim (`snapClaims_new`). -/

section geom
variable [GooseExts]

theorem walk_two {m : Tree} {j J : Ino} {a b : GoString}
    (h : walk m (.dir j) [a, b] = some (.dir J)) :
    ∃ jm, m.entry j a = some (.dir jm) ∧ m.entry jm b = some (.dir J) := by
  simp only [walk] at h
  split at h
  · rename_i n hn
    cases n with
    | dir jm =>
      simp only [walk] at h
      split at h
      · rename_i n' hn'
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨jm, hn, hn'⟩
      · cases h
    | file f => simp [walk] at h
  · cases h

/-- **No file of the snapshot directory is in a WAL area's directory**: `J` is `b` in `jm`, itself a
child, and the area `jr` is a root. -/
theorem notInArea {R : Roots} {m : Tree} (hwf : TreeWf R m) {jd jm J jr x : Ino} {rw a b c : GoString}
    (h1 : m.entry jd a = some (.dir jm)) (h2 : m.entry jm b = some (.dir J)) (hr : (rw, jr) ∈ R)
    (hx : m.entry J c = some (.file x)) : ¬ WalFs.InAreaDir m jr x := by
  rintro ⟨J', b', a', he, hj⟩
  obtain ⟨rfl, -⟩ := hwf.2.2.2.2 J c J' b' _ hx he
  obtain ⟨hjm, -⟩ := hwf.2.2.2.2 jm b jr a' _ h2 hj
  subst hjm
  exact hwf.2.2.2.1 jd a jm h1 rw hr

/-- A directory of the tree is in `dirsOf`. -/
theorem mem_dirsOf {V : Hist} {j : Ino} (hm : j ∈ V.now) : j ∈ dirsOf V := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
  exact List.mem_map.2 ⟨(j, v), (GMap.mem_toList _ _ _).2 hv, rfl⟩

/-- **The spine's directories**: in the tree and pairwise distinct. -/
theorem spineDirs {R : Roots} {m : Tree} (hwf : TreeWf R m) {jd jm J : Ino} {rd a b : GoString}
    (hd : (rd, jd) ∈ R) (h1 : m.entry jd a = some (.dir jm)) (h2 : m.entry jm b = some (.dir J)) :
    jd ∈ m ∧ jm ∈ m ∧ J ∈ m ∧ jd ≠ jm ∧ jd ≠ J ∧ jm ≠ J := by
  have hjd : jd ∈ m := hwf.1 jd (.root rd jd hd)
  have hjm : jm ∈ m := (hwf.2.2.1 jd a _ h1).2 jm (by simp [Node.dirIno])
  have hJ : J ∈ m := (hwf.2.2.1 jm b _ h2).2 J (by simp [Node.dirIno])
  refine ⟨hjd, hjm, hJ, ?_, ?_, ?_⟩
  · intro e; subst e; exact hwf.2.2.2.1 jd a jd h1 rd hd
  · intro e; subst e; exact hwf.2.2.2.1 jm b jd h2 rd hd
  · intro e; subst e
    obtain ⟨e, -⟩ := hwf.2.2.2.2 jd a jm b _ h1 h2
    subst e; exact hwf.2.2.2.1 jd a jd h1 rd hd

/-- The cur of a fresh claim on one name is the tree's entry. -/
theorem namesOf_only_cur (V : Hist) (j : Ino) (b : GoString) :
    (namesOf V j (.only [b])).cur !! b = V.now.entry j b := by
  unfold namesOf
  simp only
  rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), entsOf_lookup]

end geom

section newClaims
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

theorem nameOk_member : NameOk go!"member" := by unfold NameOk; decide

/-- **The new generation's claims on the snapshot directory's spine** (D-T7-4): out of the whole claims of
`osShared`, the path `dd/member/snap` at the fraction `1` and the snapshot directory's whole claim. -/
theorem snapClaims_new (R : Roots) (V : Hist) (dd sd : GoString) (jd jm J : Ino) (E : CoPset)
    (hE : ↑osShN ⊆ E) (hwf : TreeWf R V.now) (hR : RootsOk R) (hd : (dd, jd) ∈ R)
    (hsd : sd = joinPath dd [go!"member", go!"snap"])
    (h1 : V.now.entry jd go!"member" = some (.dir jm)) (h2 : V.now.entry jm go!"snap" = some (.dir J)) :
    ⊢ osSharedInv (GF := GF) R -∗
      ([∗list] j ∈ dirsOf V, osNames j (.except []) (DFrac.own 1) (namesOf V j (.except []))) ={E}=∗
      osPathS R sd (DFrac.own 1) J ∗
      osNames J (.except []) (DFrac.own 1) (namesOf V J (.except [])) := by
  subst hsd
  obtain ⟨hjd, hjm, hJ, hne1, hne2, hne3⟩ := spineDirs hwf hd h1 h2
  iintro #Hsh Hall
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase (mem_dirsOf hjd))).1 $$ Hall with Hall
  icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨Hd, Hall⟩
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase
    ((List.mem_erase_of_ne (Ne.symm hne1)).2 (mem_dirsOf hjm)))).1 $$ Hall with Hall
  icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨Hm, Hall⟩
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase
    ((List.mem_erase_of_ne (Ne.symm hne3)).2
      ((List.mem_erase_of_ne (Ne.symm hne2)).2 (mem_dirsOf hJ))))).1 $$ Hall with Hall
  icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨HJ, -⟩
  imod WalFs.osNames_split_only _ R V jd E hE [go!"member"] [] (by simp) (by simp) $$ Hsh Hd
    with ⟨-, Hd⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hd with Hd
  imod WalFs.osNames_split_only _ R V jm E hE [go!"snap"] [] (by simp) (by simp) $$ Hsh Hm
    with ⟨-, Hm⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hm with Hm
  imodintro
  iframe HJ
  unfold osPathS
  iexists dd, jd, [go!"member", go!"snap"]
  isplitl []
  · ipureintro
    refine ⟨hR, hd, ?_, rfl⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact nameOk_member
    · exact bootSnap.nameOk_snap
  simp only [osSpine]
  iexists _, jm
  iframe Hd
  isplitl []
  · ipureintro; rw [namesOf_only_cur]; exact h1
  iexists _, J
  iframe Hm
  isplitl [] <;> ipureintro
  · rw [namesOf_only_cur]; exact h2
  · rfl

/-- A root's path is not `[]`. -/
theorem root_ne_nil {R : Roots} (hR : RootsOk R) {r : GoString} {j : Ino} (hr : (r, j) ∈ R) :
    ([] : GoString) ≠ r := by
  obtain ⟨cs, hcs, -, hrc⟩ := (hR.2.2 _ hr).1
  intro h0
  rw [← h0] at hrc
  cases cs with
  | nil => exact hcs rfl
  | cons c cs => simp [joinPath] at hrc

/-- **Two roots' whole call permissions**, out of a generation's (`osCallPerms`), each at the key of a
path below it. -/
theorem osCallPerms_two (R : Roots) (r1 r2 p1 p2 : GoString) (j1 j2 : Ino) (hR : RootsOk R)
    (h1 : (r1, j1) ∈ R) (h2 : (r2, j2) ∈ R) (hne : r1 ≠ r2) (hu1 : IsUnder r1 p1) (hu2 : IsUnder r2 p2) :
    osCallPerms (GF := GF) R ⊢ osCallPerm (callKey R p1) 1 ∗ osCallPerm (callKey R p2) 1 := by
  rw [callKey_eq hR h1 hu1, callKey_eq hR h2 hu2]
  iintro Hp
  icases osCallPerms_root R r1 j1 hR h1 $$ Hp with ⟨H1, Hp⟩
  rw [callKey_eq hR h1 (.inl rfl)]
  have hl : GMap.delete r1 (GMap.delete [] (permMap R)) !! r2 = some () := by
    rw [GMap.lookup_delete_ne _ hne, GMap.lookup_delete_ne _ (root_ne_nil hR h2)]
    exact permMap_lookup R r2 (.inr ⟨j2, h2⟩)
  icases (BigSepM.bigSepM_delete (M := GMap GoString)
    (Φ := fun (r' : GoString) (_u : Unit) => osCallPerm (GF := GF) r' 1) (x := ()) hl).1 $$ Hp
    with ⟨H2, -⟩
  iframe H1 H2

/-- A whole call permission in halves. -/
theorem osCallPerm_halve (k : GoString) :
    osCallPerm (GF := GF) k 1 ⊢ osCallPerm k (1 : Qp).half ∗ osCallPerm k (1 : Qp).half := by
  have h := (osCallPerm_split (GF := GF) k (1 : Qp).half (1 : Qp).half).1
  rwa [Qp.half_add_half] at h

end newClaims


/-! ## The member's keep and the named hypotheses (T7, session 4)

`memberKeep`: what a run keeps for its crash. Its restart case (`memberKeepR`) is over the run's names
(`SrvKN`); the parts no task delivers yet are the abstract pieces `KeepF` (B4: the first generation's
boot phases) and `KeepB` (T10: the backend's keep, the snapshot directory's counter authority).
The second later credit is `snapDir_crash.law`'s (T8 deposits it). Each blocker enters the law as one
named hypothesis below (`abbrev <name>.law : Prop`), its docstring naming it. -/

section keepDefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **What a restartable run of member `id` keeps for a crash** (the restart case of `memberKeep`): the
restart's facts at the run's names, raft's durability (`srvDurKeep`, with the stop's token: D-T7-3),
the WAL area (`srvWalKeep`), the snapshot
directory's invariant with its token (`snapDirKeep`), the snapshot directory's durable spine
`member/snap` from the data directory's root `jd` (`osSpineDur`, D-T7-4: T8's boot makes it after the two
`TouchDirAll`s, as `osPathDur_child` does; session 5: the spine and not `osPathDur`, so that the crash law
knows `J`'s parent is no root), the program's file-system context (B7: `snapDir_crash.law` and `onFs` are at
`theFs`), and the backend's keep `KeepB k` (T10's: open or closed; K-2, 2026-12-03: the backend's open crash
record `dbCrashKeep` is no row here, since the running backend's commit invariant `cmtInvKc` owns it and moves its
data at every commit: it lives inside the open keep, and a stopped run's keep is this definition at the closed
keep). Pure geometry (session 5, T8's from the boot's roots):
the data directory `dd` is a root at `jd`, the WAL area `h.r` a root at `h.jr`, other than `dd`, the WAL
directory below it, `snapDirOf dd` the path `dd/member/snap`, and its index files' paths fit
(`snapDir_split`'s premise). -/
def memberKeepR (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB : SrvKN GF → IProp GF) : IProp GF :=
  iprop(∃ k : SrvKN GF,
    ⌜srvKNOk C.γ id cfg.DataDir' k ∧ etcd_dist.memberNmOk C.γk k.ρo⌝ ∗
    etcdstart.memberRestartFacts k.γ k.ρo id ∗ srvDurKeep k.γ id k.νk k.h ∗ srvWalKeep k.h ∗
    srvSnapKeepK k cfg.DataDir' ∗ osSpineDur k.jd [go!"member", go!"snap"] k.J ∗ KeepB k)

end keepDefs

section keep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **What the run of generation `L` keeps for its crash** (`memberGen_crash.law`'s `Keep`): the cluster's
facts, a second later credit (`snapDir_crash.law`'s; T8's obligation), and the first generation's keep
`KeepF L` (B4) or a restartable run's (`memberKeepR`). -/
def memberKeep (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepF : GooseLocalGS GF → IProp GF) (KeepB : GooseLocalGS GF → SrvKN GF → IProp GF)
    (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberClusterFacts C ∗ £ 1 ∗ (KeepF L ∨ memberKeepR C cfg id (KeepB L)))

/-- **B4's keep in a running first generation** (B4 S6): the cluster's facts, `memberKeep`'s later credit and the
first generation's keep `KeepF L`: what `memberKeep`'s first case gives the crash law `hB4`. -/
def memberKeepFC (C : etcd_dist.MemberCl) (KeepF : GooseLocalGS GF → IProp GF) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberClusterFacts C ∗ £ 1 ∗ KeepF L)

/-- **B4's keep before the boot** (B4 S6; P4-15, the pre-boot case): the cluster's facts and the generation's
untouched `memberGen` (a crash before the keep slot exists: package init, `MainDeployment`, `serverConfig`, before
`NewServer`), with no credit. -/
def memberKeepP (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberClusterFacts C ∗ ▷ etcd_dist.memberGen C cfg id)

/-- **B4, the boot phases before raft's durability** (named hypothesis): a crash of a first generation (before
`newRaftNode` allocates raft's durability, or with an unsaved first `Save`) leaves a data directory from
which the next generation starts as a first one (`memberFirstL`, with T3's leftovers; B4 S3, 2026-12-04: until
then `memberFirst`, which a crash past `TouchDirAll` falsifies, F1 of `notes/etcd-crash-b4.md`); (P4-5) a crash of a
restart before `newRaftNode` (the keep slot's `.restart false _`: raft's state not yet in `rnDurInvK`) leaves the
image it started from, from which the next generation restarts (`memberRestart`; the issue record's crash rest
for the restart's prefix generators, as T7's restart case). Needs T3 and T8's boot (kvnet's `kd_boot_choose`). -/
abbrev memberFirstCrash.law [HasExt idIssueExt] (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (id : w64) (KeepF : GooseLocalGS GF → IProp GF) (Q : OsState → OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Hist),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC GF := ⟨G, L⟩;
    (⊢ KeepF L -∗ £ 1 -∗ crashed (hC := L.goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      osInv (L := L') ={⊤}=∗
      iprop(etcd_dist.memberFirstL (hG := ⟨G, etcd_dist.atCtx L'⟩) C cfg id ∨
        etcd_dist.memberRestart (hG := ⟨G, etcd_dist.atCtx L'⟩) C id cfg.DataDir'))

end keep

/-! ## The restart's facts and image at the new generation (T7, session 6) -/

section restartImage
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- The restart's facts give the incarnation's raft names and the cluster. -/
theorem memberRestartFacts_cluster (γ : SrvRaft) (ρ : ReqNames) (id : w64) :
    etcdstart.memberRestartFacts (GF := GF) γ ρ id ⊢
      ⌜ρ.rd.raft = ⟨γ, [], W64 0⟩ ∧ ρ.rd.kv.c0 = W64 0⌝ ∗ isCluster γ.cl srvClusterN := by
  unfold etcdstart.memberRestartFacts
  iintro ⟨%hp, -, #Hs, -⟩
  obtain ⟨h1, h2, -⟩ := hp
  isplitr
  · ipureintro; exact ⟨h1, h2⟩
  rw [show γ = ρ.rd.raft.raft by rw [h1]]
  iunfold srvRaftLogInv at Hs
  icases Hs with ⟨-, Hok, -⟩
  iunfold srvClusterOk at Hok
  icases Hok with ⟨Hc, -⟩
  iexact Hc

/-- **The restart's facts at a fresh storage registry `r`** (Q4): none of them reads the registry. -/
theorem memberRestartFacts_reg (γ : SrvRaft) (ρ : ReqNames) (id : w64) (r : GName)
    (hr : ρ.rd.raft = ⟨γ, [], W64 0⟩) :
    etcdstart.memberRestartFacts (GF := GF) γ ρ id ⊢
      etcdstart.memberRestartFacts { γ with reg := r }
        { ρ with rd := { ρ.rd with raft := ⟨{ γ with reg := r }, [], W64 0⟩ } } id := by
  unfold etcdstart.memberRestartFacts
  rw [hr]
  refine BI.sep_mono (BI.pure_mono ?_) .rfl
  rintro ⟨-, a, b, c, d, e⟩
  exact ⟨rfl, a, b, c, d, e⟩

end restartImage

end memberCrash
end EtcdGrove
end Perennial
