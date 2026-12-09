/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3; branch `robust-scaffold-crashbody/2026-12-09`, not for landing).** The pieces of
`I_comp_crash` (`CompLaws.lean`), per the plan `logs/m0/crashbody-plan.md` (five lemmas: open, tree, wal, data, cases).

* `compCrash_open`: the keep (`compKeep`) after the generation's crash, with one later credit, gives its contents: the
  cluster's facts, the member invariant's content (`compMemOut`: the not-born arm or the born arm; the crashed arm is
  refuted by the keep's token and the invariant is closed at it), the WAL store's content (the representation
  `walRepR` with the lifecycle half `compWalLife`, at some `w`; closed at the crashed arm), the data store's body at some
  abstract state and sub-state, with its persistent handle (closed at the crashed arm), and the run's keep slot with its
  token (which `compSrvCrash.law` crashes, in `CompLaws.lean`).

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalBornCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepR walRep walRepC walRep_crash walAbsCrash WalAbs DataAbs DataPh WalFresh DbFresh CoupleCtx phaseOk WalMeta
  walStore walStoreN walSaved dataFresh dataBorn dataBodyAt dataH dataRep dataN isDataStore)

section open_
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The member invariant's content at a crash** (`memberInvR`'s first two arms): not born (the member's halves of the
two lifecycles at a `phaseOk` phase, the pending birth's certificates, the not-born protocol state) or born (the
persistent exports). -/
def compMemOut (X : CompExports GF) (Cc : CoupleCtx) (γw γd : GName) : IProp GF :=
  iprop((∃ (k : WalFresh) (b : DbFresh), X.walFresh γw (1 : Qp).half k ∗ X.dataFresh γd (1 : Qp).half b ∗
        ⌜phaseOk Cc k b⌝ ∗ pendingCerts X γw γd k ∗ X.unborn) ∨
    (∃ md, X.walSaved γw md ∗ X.dataBorn γd))

/-- **Open the keep at the crash** (plan lemma 1): the member invariant (one later credit: its content is not timeless,
`raftState`), the WAL store and the data store (timeless contents, no credit) are opened with their crash tokens and
closed at their crashed arms; their contents, the cluster's facts and the run's keep slot with its token come out. -/
theorem compCrash_open (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP GF) (γm : GName) (L : GooseLocalGS GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ compKeep C cfg id P γm L -∗ £ 1 -∗ crashed (hC := (atCtx L).goose_crashGS) ={⊤}=∗
      memberCrash.memberClusterFacts C ∗
      ∃ (N : CompN) (n : CompRN GF), ⌜N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R⌝ ∗
        compMemOut (compX C id N.c) P.cl.C N.γwf N.c.γf ∗
        (∃ w : WalAbs, walRepR n.a n.γk n.γhw w ∗ compWalLife N.γwf w) ∗ Perennial.EtcdGrove.Robust.walAreaInv n.a ∗
        (∃ (d : DataAbs) (ph : DataPh), dataBodyAt N.c P.cl n.g d ph) ∗ dataH N.c P.cl n.g ∗
        P.srvK L N n.γs ∗ token (GF := GF) n.γs := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro Hk Hlc #Hcr
  iunfold compKeep at Hk
  icases Hk with ⟨#Hcf, %N, %n, %γt, %γtw, %γtm, %hN, #Hds, Htd, #Hws, #Hai, Htw, Hmi, Htm, Hsk, Hts⟩
  -- the member invariant (one credit)
  iunfold memberInvR at Hmi
  imod inv_acc CoPset.subseteq_top $$ Hmi with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  ihave HM : iprop(compMemOut (compX C id N.c) P.cl.C N.γwf N.c.γf ∗ token (GF := GF) γtm) $$ [Hi Htm]
  · icases Hi with (Hu | Hb | ⟨-, Htm'⟩)
    · iframe Htm; iunfold compMemOut; ileft; iexact Hu
    · iframe Htm; iunfold compMemOut; iright; iexact Hb
    · iexfalso; iapply token_exclusive $$ Htm Htm'
  icases HM with ⟨HM, Htm⟩
  imod Hclose $$ [Htm] with -
  · inext; iright; iright; isplitr
    · iexact Hcr
    · iexact Htm
  -- the WAL store (timeless content)
  iunfold walStore at Hws
  imod inv_acc CoPset.subseteq_top $$ Hws with ⟨Hi, Hclose⟩
  imod Hi with Hi
  ihave HW : iprop((∃ w : WalAbs, walRepR n.a n.γk n.γhw w ∗ compWalLife N.γwf w) ∗ token (GF := GF) γtw) $$ [Hi Htw]
  · icases Hi with (⟨%w, -, Hrep⟩ | ⟨-, Htw'⟩)
    · iframe Htw; iexists w; iexact Hrep
    · iexfalso; iapply token_exclusive $$ Htw Htw'
  icases HW with ⟨HW, Htw⟩
  imod Hclose $$ [Htw] with -
  · inext; iright; isplitr
    · iexact Hcr
    · iexact Htw
  -- the data store (timeless content)
  iunfold isDataStore at Hds
  icases Hds with ⟨#Hdi, #Hdh⟩
  imod inv_acc CoPset.subseteq_top $$ Hdi with ⟨Hi, Hclose⟩
  imod Hi with Hi
  ihave HD : iprop((∃ (d : DataAbs) (ph : DataPh), dataBodyAt N.c P.cl n.g d ph) ∗ token (GF := GF) γt) $$ [Hi Htd]
  · icases Hi with (Hrep | ⟨-, Htd'⟩)
    · iframe Htd
      iunfold dataRep at Hrep
      icases Hrep with ⟨%d, -, %ph, Hb⟩
      iexists d, ph; iexact Hb
    · iexfalso; iapply token_exclusive $$ Htd Htd'
  icases HD with ⟨HD, Htd⟩
  imod Hclose $$ [Htd] with -
  · inext; iright; isplitr
    · iexact Hcr
    · iexact Htd
  imodintro
  isplitr
  · iexact Hcf
  iexists N, n
  isplitr
  · ipureintro; exact hN
  isplitl [HM]
  · iexact HM
  isplitl [HW]
  · iexact HW
  isplitr
  · iexact Hai
  isplitl [HD]
  · iexact HD
  isplitr
  · iexact Hdh
  iframe Hsk Hts

end open_

section life
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The member's lifecycle against the WAL store's** (the case split of plan lemma 5): the member invariant's arm and
the store's lifecycle half `compWalLife` agree. Not born: both halves of `walFresh` at the store's phase `w.fresh?`,
the member's data half, its pending certificates and the not-born protocol state. Born: the store's `w` born, and the
persistent exports. (The mixed cases are refuted by `walFresh_saved`.) -/
theorem compCrash_life (C : MemberCl) (id : w64) (N : CompN) (P : CompP GF) (w : WalAbs) :
    compMemOut (compX (GF := GF) C id N.c) P.cl.C N.γwf N.c.γf ∗ compWalLife N.γwf w ⊢
      (∃ (k : WalFresh) (b : DbFresh), ⌜w.fresh? = some k ∧ phaseOk P.cl.C k b⌝ ∗
          Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k ∗
          Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k ∗ dataFresh N.c.γf (1 : Qp).half b ∗
          pendingCerts (compX C id N.c) N.γwf N.c.γf k ∗ (compX C id N.c).unborn) ∨
        (∃ md, ⌜w.born⌝ ∗ walSaved N.γwf md ∗ dataBorn N.c.γf) := by
  unfold compMemOut compWalLife compX
  dsimp only
  iintro ⟨Hm, Hl⟩
  icases Hm with (⟨%k, %b, Hf1, Hd, %hk, Hpc, Hu⟩ | ⟨%md, Hs, Hb⟩)
  · icases Hl with (⟨%k', %hk', Hf2⟩ | ⟨%md, %hb, #Hs⟩)
    · ihave Hf1 : Perennial.EtcdGrove.Robust.walFresh (GF := GF) N.γwf (1 : Qp).half k $$ [Hf1]
      · iexact Hf1
      ihave %he := Perennial.EtcdGrove.Robust.walFresh_agree N.γwf k k' $$ [Hf1 Hf2]
      · isplitl [Hf1]
        · iexact Hf1
        · iexact Hf2
      · subst he
        ileft
        iexists k, b
        isplitr
        · ipureintro; exact ⟨hk', hk⟩
        isplitl [Hf1]
        · iexact Hf1
        isplitl [Hf2]
        · iexact Hf2
        isplitl [Hd]
        · iexact Hd
        isplitl [Hpc]
        · iexact Hpc
        iexact Hu
    · iexfalso
      iapply Perennial.EtcdGrove.Robust.walFresh_saved N.γwf (1 : Qp).half k md
      isplitl [Hf1]
      · iexact Hf1
      · iexact Hs
  · icases Hl with (⟨%k', %hk', Hf2⟩ | ⟨%md', %hb, -⟩)
    · iexfalso
      iapply Perennial.EtcdGrove.Robust.walFresh_saved N.γwf (1 : Qp).half k' md
      isplitl [Hf2]
      · iexact Hf2
      · iexact Hs
    · iright
      iexists md
      isplitr
      · ipureintro; exact hb
      isplitl [Hs]
      · iexact Hs
      · iexact Hb

/-- **The WAL store's open arm at the crash** (plan lemma 3, the arm the run's handle names): the store's handle
one-shot shot at `h` (`walHdlS`, from the run's keep slot, arms (i) and (ii) of `compSrvCrash.law`), with the area
`h.toWalA = a`, and the WAL's crash view at the new names `W'` (`memberWal_crash`'s, with the lock token and the WAL
directory's call permission's half) crash the store's representation to `walRepC` at a `walAbsCrash` successor:
`walRepR`'s closed arm is refuted by the shot one-shot (`walHdl_PS`), its open arm's handle is `h` (`walHdl_SS`), and
`walRep_crash` does the rest: the closed representation at a `walAbsCrash` successor, or, for the born open arm whose
history is lent to raft (decision (c)), the lent arm handed back with the crash view (`WalBornCrash.lean`'s
`walRepR_born_crash`'s input, the callback `rnDurK_crash.law` takes; `walRepR_born_rnDurK` composes them). -/
theorem compCrash_walOpen (a : WalA GF) (γk γhw : GName) (h : WalH GF) (ha : h.toWalA = a) (W' : WalFs.WalGS GF)
    (w : WalAbs) :
    letI := h.ext; letI := h.semOk; letI := h.has
    Perennial.EtcdGrove.Robust.walHdlS γhw h ∗ walRepR a γk γhw w ∗ WalFs.walCrashWal h.W W' ∗
      WalFs.walUnlockedTok (W := W') ∗ Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half ⊢
      (∃ w', ⌜walAbsCrash w w'⌝ ∗ walRepC { h.toWalA with W := W' } w') ∨
      (∃ (md : WalMeta) (m : Nat), ⌜∃ c H, w = .made md (c :: H) m⌝ ∗
        Perennial.EtcdGrove.Robust.walLentAt h md m ∗ WalFs.walCrashWal h.W W' ∗ WalFs.walUnlockedTok (W := W') ∗
        Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro ⟨#Hs, Hr, Hcw, Hu, Hc⟩
  iunfold walRepR at Hr
  icases Hr with (⟨%iw, %Hs', %dr, %ic, -, -, Hp⟩ | ⟨%h', #Hs', %ha', Hrep⟩)
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walHdl_PS γhw h
    isplitl [Hp]
    · iexact Hp
    · iexact Hs
  · ihave %he := Perennial.EtcdGrove.Robust.walHdl_SS γhw h h' (ha.trans ha'.symm) $$ [Hs Hs']
    · isplitr
      · iexact Hs
      · iexact Hs'
    subst he
    iapply walRep_crash h W' w
    iframe Hcw Hrep Hu Hc

end life


end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
