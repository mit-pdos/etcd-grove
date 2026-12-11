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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberWalBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.TreeSplitK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataCrash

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
two lifecycles at a `phaseOk` phase, (F12 T6) the backend-removed flag and the unsaved WAL's tie, the pending birth's
certificates, the not-born protocol state) or born (the persistent exports and, #92 P15 (i-a), the shot side). -/
def compMemOut (X : CompExports GF) (Cc : CoupleCtx) (KBn KBs : IProp GF) (γw γd γnm γhw γds : GName) : IProp GF :=
  iprop((∃ (k : WalFresh) (b : DbFresh) (s : Bool), X.walFresh γw (1 : Qp).half k ∗ X.dataFresh γd (1 : Qp).half b ∗
        ⌜phaseOk Cc k b⌝ ∗ X.walRmSt γds s ∗ phaseTie X Cc KBn KBs γnm γhw s k b ∗ pendingCerts X γw γd k ∗ X.unborn) ∨
    (∃ md, X.walSaved γw md ∗ X.dataBorn γd ∗ KBs))

/-- **Open the keep at the crash** (plan lemma 1): the member invariant (one later credit: its content is not timeless,
`raftState`), the WAL store and the data store (timeless contents, no credit) are opened with their crash tokens and
closed at their crashed arms; their contents, the cluster's facts, the ids row `compIdsK` (Q2) and the run's keep slot with
its token come out. -/
theorem compCrash_open (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP GF) (γm : GName) (L : GooseLocalGS GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ compKeep C cfg id P γm L -∗ £ 1 -∗ crashed (hC := (atCtx L).goose_crashGS) ={⊤}=∗
      memberCrash.memberClusterFacts C ∗
      ∃ (N : CompN) (n : CompRN GF), ⌜N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R ∧ compGeo N.c n.a ∧ n.g.γbn = n.γbn ∧ n.g.γpn = n.γpn⌝ ∗
        compMemOut (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.γwf N.c.γf n.γnm n.γhw n.γds ∗
        (∃ w : WalAbs, walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗ compWalLife N.γwf n.γbn n.γpn n.g.γwt w) ∗ Perennial.EtcdGrove.Robust.walAreaInv n.a ∗
        compIdsK C id N.c.γd n.γbn L ∗
        (∃ (d : DataAbs) (ph : DataPh), dataBodyAt N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d ph) ∗ dataH N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g ∗
        P.srvK L N n ∗ token (GF := GF) n.γs := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro Hk Hlc #Hcr
  iunfold compKeep at Hk
  icases Hk with ⟨#Hcf, %N, %n, %γt, %γtw, %γtm, %hN, #Hds, Htd, #Hws, #Hai, #Hids, Htw, Hmi, Htm, Hsk, Hts⟩
  -- the member invariant (one credit)
  iunfold memberInvR at Hmi
  imod inv_acc CoPset.subseteq_top $$ Hmi with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  ihave HM : iprop(compMemOut (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.γwf N.c.γf n.γnm n.γhw n.γds ∗ token (GF := GF) γtm) $$ [Hi Htm]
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
  ihave HW : iprop((∃ w : WalAbs, walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗ compWalLife N.γwf n.γbn n.γpn n.g.γwt w) ∗ token (GF := GF) γtw) $$ [Hi Htw]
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
  ihave HD : iprop((∃ (d : DataAbs) (ph : DataPh), dataBodyAt N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d ph) ∗ token (GF := GF) γt) $$ [Hi Htd]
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
  isplitr
  · iexact Hids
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
the member's data half, (F12 T6) its backend-removed flag and the unsaved WAL's tie, its pending certificates and the
not-born protocol state. Born: the store's `w` born, and the
persistent exports. (The mixed cases are refuted by `walFresh_saved`.) -/
theorem compCrash_life (C : MemberCl) (id : w64) (N : CompN) (P : CompP GF)
    (g : Perennial.EtcdGrove.Robust.DataG) (γrl γbn γpn γwt γnm γhw γds : GName) (w : WalAbs) :
    compMemOut (compX (GF := GF) C id N.c g γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.γwf N.c.γf γnm γhw γds ∗ compWalLife N.γwf γbn γpn γwt w ⊢
      (∃ (k : WalFresh) (b : DbFresh) (s : Bool), ⌜w.fresh? = some k ∧ phaseOk P.cl.C k b⌝ ∗
          Perennial.EtcdGrove.Robust.walRmB γds s ∗ phaseTie (compX C id N.c g γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) γnm γhw s k b ∗
          Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k ∗
          Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k ∗ dataFresh N.c.γf (1 : Qp).half b ∗
          pendingCerts (compX C id N.c g γrl) N.γwf N.c.γf k ∗ (compX C id N.c g γrl).unborn ∗
          compUnbornK γbn k) ∨
        (∃ md, ⌜w.born⌝ ∗ walSaved N.γwf md ∗ dataBorn N.c.γf ∗ P.cl.KBshot N.γkb) := by
  unfold compMemOut compWalLife compWalLifeU compX
  dsimp only
  iintro ⟨Hm, Hl⟩
  icases Hm with (⟨%k, %b, %s, Hf1, Hd, %hk, Hrs, Hti, Hpc, Hu⟩ | ⟨%md, Hs, Hb, HKs⟩)
  · icases Hl with (⟨%k', %hk', Hf2, Hun, -⟩ | ⟨%md, %hb, #Hs, -⟩)
    · ihave Hf1 : Perennial.EtcdGrove.Robust.walFresh (GF := GF) N.γwf (1 : Qp).half k $$ [Hf1]
      · iexact Hf1
      ihave %he := Perennial.EtcdGrove.Robust.walFresh_agree N.γwf k k' $$ [Hf1 Hf2]
      · isplitl [Hf1]
        · iexact Hf1
        · iexact Hf2
      · subst he
        ileft
        iexists k, b, s
        isplitr
        · ipureintro; exact ⟨hk', hk⟩
        isplitl [Hrs]
        · iexact Hrs
        isplitl [Hti]
        · iexact Hti
        isplitl [Hf1]
        · iexact Hf1
        isplitl [Hf2]
        · iexact Hf2
        isplitl [Hd]
        · iexact Hd
        isplitl [Hpc]
        · iexact Hpc
        iframe Hu Hun
    · iexfalso
      iapply Perennial.EtcdGrove.Robust.walFresh_saved N.γwf (1 : Qp).half k md
      isplitl [Hf1]
      · iexact Hf1
      · iexact Hs
  · icases Hl with (⟨%k', %hk', Hf2, -, -⟩ | ⟨%md', %hb, -, -⟩)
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
      iframe Hb HKs

/-- **The WAL store's open arm at the crash** (plan lemma 3, the arm the run's handle names): the store's handle
one-shot shot at `h` (`walHdlS`, from the run's keep slot, arms (i) and (ii) of `compSrvCrash.law`), with the area
`h.toWalA = a`, and the WAL's crash view at the new names `W'` (`memberWal_crash`'s, with the lock token and the WAL
directory's call permission's half) crash the store's representation to `walRepC` at a `walAbsCrash` successor:
`walRepR`'s closed arm is refuted by the shot one-shot (`walHdl_QS`: the store's quarter, S0 reshape R3), its open arm's handle is `h` (`walHdl_SS`), and
`walRep_crash` does the rest: the closed representation at a `walAbsCrash` successor, or, for the born open arm whose
history is lent to raft (decision (c)), the lent arm handed back with the crash view (`WalBornCrash.lean`'s
`walRepR_born_crash`'s input, the callback `rnDurK_crash.law` takes; `walRepR_born_rnDurK` composes them). -/
theorem compCrash_walOpen (a : WalA GF) (γk γhw γhw2 γnm γds : GName) (h : WalH GF) (ha : h.toWalA = a)
    (W' : WalFs.WalGS GF) (w : WalAbs) :
    letI := h.ext; letI := h.semOk; letI := h.has
    Perennial.EtcdGrove.Robust.walHdlCur γhw γhw2 h ∗ walRepR a γk γhw γhw2 γnm γds w ∗ WalFs.walCrashWal h.W W' ∗
      WalFs.walUnlockedTok (W := W') ∗ Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half ⊢
      (∃ w', ⌜walAbsCrash w w'⌝ ∗ walRepC { h.toWalA with W := W' } w') ∨
      (∃ (md : WalMeta) (m : Nat), ⌜∃ H, w = .made md H m⌝ ∗
        Perennial.EtcdGrove.Robust.walLentAt h md m ∗ WalFs.walCrashWal h.W W' ∗ WalFs.walUnlockedTok (W := W') ∗
        Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro ⟨Hcur, Hr, Hcw, Hu, Hc⟩
  iunfold walRepR at Hr
  icases Hr with (⟨%iw, %Hs', %dr, %ic, -, -, Hp, -⟩ | ⟨%h', Hcur', %ha', Hrep⟩ | ⟨Hf, -⟩)
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walHdlCur_Q γhw γhw2 h $$ [Hp Hcur]
    iframe Hp Hcur
  rotate_left
  · iexfalso
    iunfold Perennial.EtcdGrove.Robust.walHdlCur at Hcur
    icases Hcur with (⟨#Hs, -⟩ | ⟨%h0, #Hs, -⟩)
    · iapply Perennial.EtcdGrove.Robust.walFreshK_shot a γk γhw γnm γds w h $$ [Hs Hf]; iframe Hs Hf
    · iapply Perennial.EtcdGrove.Robust.walFreshK_shot a γk γhw γnm γds w h0 $$ [Hs Hf]; iframe Hs Hf
  · ihave %he := Perennial.EtcdGrove.Robust.walHdlCur_SS γhw γhw2 h h' (ha.trans ha'.symm) $$ [Hcur Hcur']
    · iframe Hcur Hcur'
    subst he
    ihave Hrep := Perennial.EtcdGrove.Robust.walRepK_rep γk γhw2 h w $$ Hrep
    iapply walRep_crash h W' w
    iframe Hcw Hrep Hu Hc

end life

section tree
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The file system's crash for the components** (plan lemma 2): from the run's WAL keep `srvWalKeep h` (arms (i) and
(ii) of `compSrvCrash.law`), the crash, the next generation's `osInv` and the crash rest, and the data directory's durable
spine `jd/member/snap` to `J` (the born body's, `dataBodyAt`'s `.moved`/`.run`/`.ropen`/`.ren` arms): the WAL's crash view
at new names `W'` with its lock token and the WAL directory's whole call permission (`compCrash_walOpen`'s inputs), its crash token and area invariant (`walAreaOk`: the new disk's `walCrashTok`, `walAreaInv`; all at
`L'`), and everything `dataBodyCrashAt` takes (DataRep.lean): the next generation's shared invariant at `c.R`, the whole
claims on every directory outside the WAL area but the snapshot directory (`Js`, covering `jd` and `jm`), `snapDirKept`
(from the spine), `dataSnapNew` at its directory arm (`J`'s whole claim, `osInv` and the snapshot path's whole call
permission), its pure premises, and the crash rest with the WAL area's files taken, switched. The geometry (`hcR`, `hd`,
`hne`, `hr`, `hia`, `hsd`) and the file system's context `hfs` are premises: see the report (where `I_comp_crash` gets
them). Built from `memberWal_crashBoot` (the WAL area's crash and the tree's), `spine_bootRest` and `osCallPerms_two`, as
`treeSplitKW` but with the snapshot directory's claim left whole (n2os's reshape of `dataSnapNew`). -/
theorem compCrash_tree (L L' : GooseLocalGS GF) (h : WalH GF) (hext : h.ext = Sf)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (c : Perennial.EtcdGrove.Robust.DataN) (jd J : Fs.Ino) (hcR : c.R = h.R) (hd : (c.dd, jd) ∈ h.R)
    (hne : c.dd ≠ h.r) (hr : (h.r, h.jr) ∈ h.R) (hia : WalFs.InArea h.r h.dir go!"wal")
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfs : ∃ cx, backend.theFs GF = some cx)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32) :
    ⊢ srvWalKeep (hG := ⟨G, atCtx L⟩) h -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      osSpineDur (hG := ⟨G, atCtx L⟩) jd [go!"member", go!"snap"] J ={⊤}=∗
      ∃ (W' : WalFs.WalGS GF) (D' Js : List Fs.Ino),
        (letI := h.ext; letI := h.semOk; letI := h.has;
          iprop(⌜W'.roots = h.R⌝ ∗ WalFs.walCrashWal h.W W' ∗ WalFs.walUnlockedTok (W := W') ∗
            Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.dir) 1 ∗ WalFs.walCrashTok (W := W') ∗
            WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r)) ∗
        Fs.osSharedInv (L := atCtx L') c.R ∗
        ([∗list] j ∈ Js, Fs.osNames (L := atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) ∗
        snapCrash.snapDirKept (hG := ⟨G, atCtx L⟩) c.R V' (config.snapDirOf c.dd) ∗
        Perennial.EtcdGrove.Robust.dataSnapNew L' c V' ∗
        ⌜V'.2 = [] ∧ Fs.TreeWf c.R V'.now ∧
          (∀ jd, (c.dd, jd) ∈ c.R → jd ∈ Js ∧ ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → jm ∈ Js) ∧
          (∀ jd jm J, (c.dd, jd) ∈ c.R → V'.now.entry jd go!"member" = some (.dir jm) →
            V'.now.entry jm go!"snap" = some (.dir J) → Fs.lookupH c.R V' (config.snapDirOf c.dd) = some (.dir J)) ∧
          (∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D' ++ [], ∀ j b, WalFs.TDesc V'.now jd j →
            V'.now.entry j b ≠ some (.file i))⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) (D' ++ []) true V' := by
  obtain ⟨cx, hcx⟩ := hfs
  have hcS : cx.S = Sf := cx.has.sem_eq.symm.trans Hf.sem_eq
  have hnf : @backend.FsNoErrAll Sf := hcS ▸ cx.ne
  have hfsA := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := hnf)
  have hkept : snapCrash.snapDirKept (hG := ⟨G, atCtx L⟩) c.R V' (config.snapDirOf c.dd) =
      snapCrash.snapDirKeptF (hG := ⟨G, atCtx L⟩) c.R V' (config.snapDirOf c.dd) :=
    backend.onFs_some hfsA _
  rw [hkept]
  obtain ⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γ, md, γh⟩ := h
  simp only at hext hcR hd hne hr hia ⊢
  subst hext
  iintro Hk #Hcr #Hos Hrest #Hsp
  iunfold srvWalKeep at Hk
  icases Hk with ⟨Hwi, Hwt, #Hsh⟩
  imod Fs.osSharedInv_rootsOk (L := atCtx L) R (E := ⊤) (by simp) $$ Hsh with %hRok
  imod memberCrash.osSpineDur_crash Q (atCtx L) (atCtx L') [] false V' R ⊤ (by simp) [go!"member", go!"snap"] jd J
    $$ Hsh Hrest Hsp with ⟨%hw, Hrest⟩
  obtain ⟨jm, h1, h2⟩ := memberCrash.walk_two hw
  ihave #Hpd : osPathDur (hG := ⟨G, atCtx L⟩) R (config.snapDirOf c.dd) J $$ []
  · iunfold osPathDur
    iexists c.dd, jd, [go!"member", go!"snap"]
    isplitr
    · ipureintro
      refine ⟨hRok, hd, ?_, hsd⟩
      intro c' hc
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
      rcases hc with rfl | rfl
      · exact memberCrash.nameOk_member
      · exact bootSnap.nameOk_snap
    iexact Hsp
  imod memberCrash.osPathDur_lookup Q (atCtx L) (atCtx L') [] false V' R ⊤ (by simp) _ J $$ Hsh Hrest Hpd
    with ⟨%hJ, Hrest⟩
  ihave #Hkr := memberCrash.snapDirKeptR_of (atCtx L) R V' _ J hJ $$ Hpd
  imod memberCrash.memberWal_crashBoot L L'
      ⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γ, md, γh⟩ Q hQ V' []
      (by simp) hr hrb henc ⊤ (by simp) (by simp) $$ [Hwi Hwt] Hcr Hos Hrest
    with ⟨%W', %D', Hcw, Hu, Hct', #Hok', -, -, Hall, #Hsh', -, Hperms, %hp, Hrest⟩
  · iunfold srvWalKeep
    isplitl [Hwi]; · iexact Hwi
    isplitl [Hwt]; · iexact Hwt
    iexact Hsh
  obtain ⟨hWR, hwf, hV2, hD'⟩ := hp
  have hjne : jd ≠ jr := by
    intro e; subst e
    exact hne (congrArg Prod.fst (FromMathlib.inj_on_of_nodup_map hRok.2.1 hd hr rfl))
  obtain ⟨hb1, hb2, hb3⟩ := crashK.spine_bootRest hwf hr hd hjne h1 h2
  obtain ⟨-, -, -, -, hdJ, hmJ⟩ := memberCrash.spineDirs hwf hd h1 h2
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase hb3)).1 $$ Hall with ⟨HJ, HJs⟩
  icases memberCrash.osCallPerms_two (hG := ⟨G, atCtx L'⟩) R c.dd r (config.snapDirOf c.dd) r jd jr hRok hd hr hne
    (by rw [hsd]; exact Fs.isUnder_joinPath _ _) (.inl rfl) $$ Hperms with ⟨Hcs, Hcw'⟩
  have hk := memberCrash.walDir_callKey R r dir jr hRok hr hia
  imodintro
  iexists W', D', (WalFs.bootRest V'.now jr).erase J
  isplitl [Hcw Hu Hcw' Hct']
  · isplitr; · ipureintro; exact hWR
    isplitl [Hcw]; · iexact Hcw
    isplitl [Hu]; · iexact Hu
    isplitl [Hcw']; · rw [hk]; iexact Hcw'
    isplitl [Hct']; · iexact Hct'
    iexact Hok'
  rw [hcR]
  isplitr; · iexact Hsh'
  isplitl [HJs]; · iexact HJs
  isplitr
  · iunfold snapCrash.snapDirKeptF; iunfold memberCrash.snapDirKeptR at Hkr; iexact Hkr
  isplitl [HJ Hcs]
  · simp only [Perennial.EtcdGrove.Robust.dataSnapNew, Perennial.EtcdGrove.Robust.dataSnapOwnJ]
    iright
    iexists J
    isplitr; · ipureintro; rw [hcR]; exact hJ
    isplitl [Hcs]
    · isplitr; · iexact Hos
      rw [hcR]; iexact Hcs
    iexact HJ
  isplitr
  · ipureintro
    have hroot : ∀ jd', (c.dd, jd') ∈ R → jd' = jd := fun jd' h' =>
      congrArg Prod.snd (FromMathlib.inj_on_of_nodup_map hRok.1 h' hd rfl)
    refine ⟨hV2, hwf, ?_, ?_, ?_⟩
    · intro jd' hjd'
      obtain rfl := hroot jd' hjd'
      refine ⟨(List.mem_erase_of_ne hdJ).2 hb1, fun jm' h1' => ?_⟩
      rw [h1] at h1'
      simp only [Option.some.injEq, Fs.Node.dir.injEq] at h1'
      subst h1'
      exact (List.mem_erase_of_ne hmJ).2 hb2
    · intro jd' jm' J' hjd' h1' h2'
      obtain rfl := hroot jd' hjd'
      rw [hsd]
      unfold Fs.lookupH
      rw [Fs.lookup_joinPath (st := Fs.Hist.st R V') hRok hd (cs := [go!"member", go!"snap"]) (by
        intro c' hc
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
        rcases hc with rfl | rfl
        · exact memberCrash.nameOk_member
        · exact bootSnap.nameOk_snap)]
      rw [Fs.histSt_tree]
      simp only [Fs.walk, h1', h2']
    · intro jd' hjd' i hi j b hdesc hx
      obtain rfl := hroot jd' hjd'
      rw [List.append_nil] at hi
      obtain ⟨J0, b0, a0, he0, hj0⟩ := hD' i hi
      obtain ⟨rfl, -⟩ := hwf.2.2.2.2 j b J0 b0 _ hx he0
      exact EtcdGrove.tDesc_two_roots hwf hr hd hjne hdesc (.step _ _ _ .refl hj0)
  iexact Hrest

/-- (D11, H7-d11 2026-12-09) **`compCrash_tree` before the backend's move** (`.first`/`.opened`: no durable spine in
the body): the same outputs but `snapDirKept`, at the data directory's root `jd`, the snapshot directory's claim at its
directory arm when the crashed tree `V'` names a directory at its path (`Js` the boot rest without it), at its other arm
otherwise (`Js` the whole boot rest). -/
theorem compCrash_treeF (L L' : GooseLocalGS GF) (h : WalH GF) (hext : h.ext = Sf)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (c : Perennial.EtcdGrove.Robust.DataN) (jd : Fs.Ino) (hcR : c.R = h.R) (hd : (c.dd, jd) ∈ h.R)
    (hne : c.dd ≠ h.r) (hr : (h.r, h.jr) ∈ h.R) (hia : WalFs.InArea h.r h.dir go!"wal")
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32) :
    ⊢ srvWalKeep (hG := ⟨G, atCtx L⟩) h -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ={⊤}=∗
      ∃ (W' : WalFs.WalGS GF) (D' Js : List Fs.Ino),
        (letI := h.ext; letI := h.semOk; letI := h.has;
          iprop(⌜W'.roots = h.R⌝ ∗ WalFs.walCrashWal h.W W' ∗ WalFs.walUnlockedTok (W := W') ∗
            Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.dir) 1 ∗ WalFs.walCrashTok (W := W') ∗
            WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r)) ∗
        Fs.osSharedInv (L := atCtx L') c.R ∗
        ([∗list] j ∈ Js, Fs.osNames (L := atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) ∗
        Perennial.EtcdGrove.Robust.dataSnapNew L' c V' ∗
        ⌜V'.2 = [] ∧ Fs.TreeWf c.R V'.now ∧
          (∀ jd, (c.dd, jd) ∈ c.R → jd ∈ Js ∧ ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → jm ∈ Js) ∧
          (∀ jd jm J, (c.dd, jd) ∈ c.R → V'.now.entry jd go!"member" = some (.dir jm) →
            V'.now.entry jm go!"snap" = some (.dir J) → Fs.lookupH c.R V' (config.snapDirOf c.dd) = some (.dir J)) ∧
          (∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D' ++ [], ∀ j b, WalFs.TDesc V'.now jd j →
            V'.now.entry j b ≠ some (.file i))⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) (D' ++ []) true V' := by
  obtain ⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γ, md, γh⟩ := h
  simp only at hext hcR hd hne hr hia ⊢
  subst hext
  iintro Hk #Hcr #Hos Hrest
  iunfold srvWalKeep at Hk
  icases Hk with ⟨Hwi, Hwt, #Hsh⟩
  imod Fs.osSharedInv_rootsOk (L := atCtx L) R (E := ⊤) (by simp) $$ Hsh with %hRok
  imod memberCrash.memberWal_crashBoot L L'
      ⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γ, md, γh⟩ Q hQ V' []
      (by simp) hr hrb henc ⊤ (by simp) (by simp) $$ [Hwi Hwt] Hcr Hos Hrest
    with ⟨%W', %D', Hcw, Hu, Hct', #Hok', -, -, Hall, #Hsh', -, Hperms, %hp, Hrest⟩
  · iunfold srvWalKeep
    isplitl [Hwi]; · iexact Hwi
    isplitl [Hwt]; · iexact Hwt
    iexact Hsh
  obtain ⟨hWR, hwf, hV2, hD'⟩ := hp
  have hjne : jd ≠ jr := by
    intro e; subst e
    exact hne (congrArg Prod.fst (FromMathlib.inj_on_of_nodup_map hRok.2.1 hd hr rfl))
  have hroot : ∀ jd', (c.dd, jd') ∈ R → jd' = jd := fun jd' h' =>
    congrArg Prod.snd (FromMathlib.inj_on_of_nodup_map hRok.1 h' hd rfl)
  have hnok : ∀ c' ∈ [go!"member", go!"snap"], Perennial.NameOk c' := by
    intro c' hc
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
    rcases hc with rfl | rfl
    · exact memberCrash.nameOk_member
    · exact bootSnap.nameOk_snap
  have hlkw : Fs.lookupH R V' (config.snapDirOf c.dd) =
      Fs.walk V'.now (.dir jd) [go!"member", go!"snap"] := by
    rw [hsd]
    unfold Fs.lookupH
    rw [Fs.lookup_joinPath (st := Fs.Hist.st R V') hRok hd (cs := [go!"member", go!"snap"]) hnok, Fs.histSt_tree]
  have hlk : ∀ jd jm J, (c.dd, jd) ∈ R → V'.now.entry jd go!"member" = some (.dir jm) →
      V'.now.entry jm go!"snap" = some (.dir J) → Fs.lookupH R V' (config.snapDirOf c.dd) = some (.dir J) := by
    intro jd' jm' J' hjd' h1' h2'
    obtain rfl := hroot jd' hjd'
    rw [hlkw]
    simp only [Fs.walk, h1', h2']
  have hDf : ∀ jd, (c.dd, jd) ∈ R → ∀ i ∈ D' ++ [], ∀ j b, WalFs.TDesc V'.now jd j →
      V'.now.entry j b ≠ some (.file i) := by
    intro jd' hjd' i hi j b hdesc hx
    obtain rfl := hroot jd' hjd'
    rw [List.append_nil] at hi
    obtain ⟨J0, b0, a0, he0, hj0⟩ := hD' i hi
    obtain ⟨rfl, -⟩ := hwf.2.2.2.2 j b J0 b0 _ hx he0
    exact EtcdGrove.tDesc_two_roots hwf hr hd hjne hdesc (.step _ _ _ .refl hj0)
  icases memberCrash.osCallPerms_two (hG := ⟨G, atCtx L'⟩) R c.dd r (config.snapDirOf c.dd) r jd jr hRok hd hr hne
    (by rw [hsd]; exact Fs.isUnder_joinPath _ _) (.inl rfl) $$ Hperms with ⟨Hcs, Hcw'⟩
  have hk := memberCrash.walDir_callKey R r dir jr hRok hr hia
  by_cases hJex : ∃ J, Fs.lookupH R V' (config.snapDirOf c.dd) = some (.dir J)
  · obtain ⟨J, hJ⟩ := hJex
    rw [hlkw] at hJ
    obtain ⟨jm, h1, h2⟩ := memberCrash.walk_two hJ
    rw [← hlkw] at hJ
    obtain ⟨hb1, hb2, hb3⟩ := crashK.spine_bootRest hwf hr hd hjne h1 h2
    obtain ⟨-, -, -, -, hdJ, hmJ⟩ := memberCrash.spineDirs hwf hd h1 h2
    icases (BigSepL.bigSepL_perm (List.perm_cons_erase hb3)).1 $$ Hall with ⟨HJ, HJs⟩
    imodintro
    iexists W', D', (WalFs.bootRest V'.now jr).erase J
    isplitl [Hcw Hu Hcw' Hct']
    · isplitr; · ipureintro; exact hWR
      isplitl [Hcw]; · iexact Hcw
      isplitl [Hu]; · iexact Hu
      isplitl [Hcw']; · rw [hk]; iexact Hcw'
      isplitl [Hct']; · iexact Hct'
      iexact Hok'
    rw [hcR]
    isplitr; · iexact Hsh'
    isplitl [HJs]; · iexact HJs
    isplitl [HJ Hcs]
    · simp only [Perennial.EtcdGrove.Robust.dataSnapNew, Perennial.EtcdGrove.Robust.dataSnapOwnJ]
      iright
      iexists J
      isplitr; · ipureintro; rw [hcR]; exact hJ
      isplitl [Hcs]
      · isplitr; · iexact Hos
        rw [hcR]; iexact Hcs
      iexact HJ
    isplitr
    · ipureintro
      refine ⟨hV2, hwf, ?_, hlk, hDf⟩
      intro jd' hjd'
      obtain rfl := hroot jd' hjd'
      refine ⟨(List.mem_erase_of_ne hdJ).2 hb1, fun jm' h1' => ?_⟩
      rw [h1] at h1'
      simp only [Option.some.injEq, Fs.Node.dir.injEq] at h1'
      subst h1'
      exact (List.mem_erase_of_ne hmJ).2 hb2
    iexact Hrest
  · imodintro
    iexists W', D', WalFs.bootRest V'.now jr
    isplitl [Hcw Hu Hcw' Hct']
    · isplitr; · ipureintro; exact hWR
      isplitl [Hcw]; · iexact Hcw
      isplitl [Hu]; · iexact Hu
      isplitl [Hcw']; · rw [hk]; iexact Hcw'
      isplitl [Hct']; · iexact Hct'
      iexact Hok'
    rw [hcR]
    isplitr; · iexact Hsh'
    isplitl [Hall]; · iexact Hall
    isplitr
    · simp only [Perennial.EtcdGrove.Robust.dataSnapNew]
      ileft; ipureintro
      intro J hJ; exact hJex ⟨J, by rw [← hcR]; exact hJ⟩
    isplitr
    · ipureintro
      refine ⟨hV2, hwf, ?_, hlk, hDf⟩
      intro jd' hjd'
      obtain rfl := hroot jd' hjd'
      have hjdm : jd' ∈ V'.now := hwf.1 jd' (.root _ jd' hd)
      refine ⟨crashK.mem_bootRest_desc hwf hr hd hjne .refl hjdm, fun jm' h1' => ?_⟩
      have hjm : jm' ∈ V'.now := (hwf.2.2.1 jd' go!"member" _ h1').2 jm' (by simp [Fs.Node.dirIno])
      exact crashK.mem_bootRest_desc hwf hr hd hjne (.step _ _ _ .refl h1') hjm
    iexact Hrest

end tree

section data
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The data body's durable spine** (persistent, read off the body, which is kept): past the first start's open
(`.moved`, and the born sub-states), the data directory is a root `jd` of the component's roots and `jd/member/snap` is a
durable spine to some `J` (`compCrash_tree`'s input). The first start's `.first`/`.opened` hold no spine. -/
theorem dataBodyAt_spine (L : GooseLocalGS GF) (c : Perennial.EtcdGrove.Robust.DataN)
    (cl : Perennial.EtcdGrove.Robust.DataCl GF) (g : Perennial.EtcdGrove.Robust.DataG) (d : DataAbs) (ph : DataPh)
    (hph : ph ≠ .first ∧ ph ≠ .opened) :
    dataBodyAt (hG := ⟨G, atCtx L⟩) c cl g d ph ⊢ dataBodyAt (hG := ⟨G, atCtx L⟩) c cl g d ph ∗
      ∃ jd J, ⌜(c.dd, jd) ∈ c.R⌝ ∗ osSpineDur (hG := ⟨G, atCtx L⟩) jd [go!"member", go!"snap"] J := by
  cases ph with
  | first => exact absurd rfl hph.1
  | opened => exact absurd rfl hph.2
  | moved =>
    unfold dataBodyAt
    iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %b, %x, %hp, Hf, Hx, Hd, #Hsp, Hr⟩
    iunfold Perennial.EtcdGrove.Robust.dataDirs at Hd
    icases Hd with ⟨%hd, Hd⟩
    isplitl [Hf Hx Hd Hr]
    · iexists blank, jd, cd, ms, n, Dd, J, i0, Dl, Dc, b, x
      isplitr; · ipureintro; exact hp
      isplitl [Hf]; · iexact Hf
      isplitl [Hx]; · iexact Hx
      isplitl [Hd]
      · iunfold Perennial.EtcdGrove.Robust.dataDirs
        isplitr; · ipureintro; exact hd
        iexact Hd
      isplitr; · iexact Hsp
      iexact Hr
    · iexists jd, J
      isplitr; · ipureintro; exact hd.1
      iexact Hsp
  | run o =>
    unfold dataBodyAt
    iintro ⟨%jd, %J, %i0, %Dl, %Dc, %x, %no, %hp, Hb, Hx, #Hsp, Hr⟩
    isplitl [Hb Hx Hr]
    · iexists jd, J, i0, Dl, Dc, x, no
      isplitr; · ipureintro; exact hp
      isplitl [Hb]; · iexact Hb
      isplitl [Hx]; · iexact Hx
      isplitr; · iexact Hsp
      iexact Hr
    · iexists jd, J
      isplitr; · ipureintro; exact hp.2.1
      iexact Hsp
  | ropen _ _ =>
    unfold dataBodyAt
    iintro ⟨%jd, %J, %i0, %Dl, %Dc, %x, %hp, Hb, Hx, #Hsp, Hr⟩
    isplitl [Hb Hx Hr]
    · iexists jd, J, i0, Dl, Dc, x
      isplitr; · ipureintro; exact hp
      isplitl [Hb]; · iexact Hb
      isplitl [Hx]; · iexact Hx
      isplitr; · iexact Hsp
      iexact Hr
    · iexists jd, J
      isplitr; · ipureintro; exact hp.2.1
      iexact Hsp
  | ren j =>
    unfold dataBodyAt
    iintro ⟨%jd, %J, %i0, %is, %Ka, %Kb, %Dn, %Ds, %x, %xr, %er, %hp, Hb, Hx, #Hsp, Hr⟩
    isplitl [Hb Hx Hr]
    · iexists jd, J, i0, is, Ka, Kb, Dn, Ds, x, xr, er
      isplitr; · ipureintro; exact hp
      isplitl [Hb]; · iexact Hb
      isplitl [Hx]; · iexact Hx
      isplitr; · iexact Hsp
      iexact Hr
    · iexists jd, J
      isplitr; · ipureintro; exact hp.2.2.1
      iexact Hsp
  | live j dur m =>
    cases dur
    · unfold dataBodyAt
      iintro ⟨%jd, %J, %i0, %is, %Dl, %Dc, %Ds, %x, %xs, %xr, %er, %nn, %hp, Hb, Hx, #Hsp, Hr⟩
      isplitl [Hb Hx Hr]
      · iexists jd, J, i0, is, Dl, Dc, Ds, x, xs, xr, er, nn
        isplitr; · ipureintro; exact hp
        isplitl [Hb]; · iexact Hb
        isplitl [Hx]; · iexact Hx
        isplitr; · iexact Hsp
        iexact Hr
      · iexists jd, J
        isplitr; · ipureintro; exact hp.2.2.1
        iexact Hsp
    · unfold dataBodyAt
      iintro ⟨%jd, %J, %is, %Ds, %x, %hp, Hb, Hx, #Hsp, Hr⟩
      isplitl [Hb Hx Hr]
      · iexists jd, J, is, Ds, x
        isplitr; · ipureintro; exact hp
        isplitl [Hb]; · iexact Hb
        isplitl [Hx]; · iexact Hx
        isplitr; · iexact Hsp
        iexact Hr
      · iexists jd, J
        isplitr; · ipureintro; exact hp.2.2.1
        iexact Hsp

/-- **The components' file-system crash and the data body's** (plan lemmas 2 and 4 composed; the non-vacuity witness
of `dataBodyCrashAt`, built from what `compCrash_open` gives a member past its first open): the body's spine
(`dataBodyAt_spine`), the tree's crash (`compCrash_tree`) and `dataBody_crash` at three credits. Out: the WAL's crash
view for `compCrash_walOpen`, and the data directory at rest at a `dataAbsCrashP` successor (D10: at an open arm, the payload's backend; consumed by nobody), carried. -/
theorem compCrash_data (L L' : GooseLocalGS GF) (h : WalH GF) (hext : h.ext = Sf)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist)
    (c : Perennial.EtcdGrove.Robust.DataN) (cl : Perennial.EtcdGrove.Robust.DataCl GF)
    (g : Perennial.EtcdGrove.Robust.DataG) (d : DataAbs) (ph : DataPh) (hph : ph ≠ .first ∧ ph ≠ .opened)
    (hcR : c.R = h.R) (hne : c.dd ≠ h.r) (hr : (h.r, h.jr) ∈ h.R) (hia : WalFs.InArea h.r h.dir go!"wal")
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, Fs.PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hfs : ∃ cx, backend.theFs GF = some cx)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32) :
    ⊢ srvWalKeep (hG := ⟨G, atCtx L⟩) h -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      £ 1 -∗ £ 1 -∗ £ 1 -∗
      dataH (hG := ⟨G, atCtx L⟩) c cl g -∗ dataBodyAt (hG := ⟨G, atCtx L⟩) c cl g d ph -∗
      Perennial.EtcdGrove.Robust.dataUnbornIn (hG := ⟨G, atCtx L⟩) c g ph ={⊤}=∗
      ∃ (W' : WalFs.WalGS GF) (d' : DataAbs) (born : Bool) (D2 : List Fs.Ino),
        (letI := h.ext; letI := h.semOk; letI := h.has;
          iprop(⌜W'.roots = h.R⌝ ∗ WalFs.walCrashWal h.W W' ∗ WalFs.walUnlockedTok (W := W') ∗
            Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.dir) 1 ∗ WalFs.walCrashTok (W := W') ∗
            WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r)) ∗
        ⌜Perennial.EtcdGrove.Robust.dataAbsCrashP ph d d'⌝ ∗ Perennial.EtcdGrove.Robust.dataUnbornOut (hG := ⟨G, atCtx L⟩) c g ph ∗
        Perennial.EtcdGrove.Robust.dataIdle L' c cl born d' ∗
        Perennial.EtcdGrove.Robust.dataCarry L' c cl born d' ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D2 true V' := by
  iintro Hk #Hcr #Hos Hrest Hc1 Hc2 Hc3 #HH Hb Hun
  icases dataBodyAt_spine L c cl g d ph hph $$ Hb with ⟨Hb, %jd, %J, %hd, #Hsp⟩
  rw [hcR] at hd
  imod compCrash_tree L L' h hext Q hQ V' c jd J hcR hd hne hr hia hsd hfs hrb henc $$ Hk Hcr Hos Hrest Hsp
    with ⟨%W', %D', %Js, Hw, #Hsh', HJs, Hkept, Hsn, %hp, Hrest⟩
  obtain ⟨hV2, hwf, hcov, hlk, hD⟩ := hp
  have hpm : ph.preMove = false := by cases ph <;> simp_all [DataPh.preMove]
  ihave Hkept : iprop(if ph.preMove then iprop(True) else
      snapCrash.snapDirKept (hG := ⟨G, atCtx L⟩) c.R V' (config.snapDirOf c.dd)) $$ [Hkept]
  · simp only [hpm, Bool.false_eq_true, ↓reduceIte]; iexact Hkept
  imod Perennial.EtcdGrove.Robust.dataBody_crash ph Q L L' (D' ++ []) true V' Js c cl g d hA1 hfs hV2 hwf hcov hlk
      hsd hfit hD $$ Hrest Hcr Hsh' Hc1 Hc2 Hc3 HJs Hkept Hsn HH Hb Hun
    with ⟨%d', %born, %D2, %hdc, Hout, Hidle, Hcarry, #Htie, Hrest⟩
  imodintro
  iexists W', d', born, D2 ++ (D' ++ [])
  isplitl [Hw]; · iexact Hw
  isplitr; · ipureintro; exact hdc
  isplitl [Hout]; · iexact Hout
  isplitl [Hidle]; · iexact Hidle
  isplitl [Hcarry]; · iapply Perennial.EtcdGrove.Robust.dataCarryAt_ne_first L' c cl g ph born d' hph.1 $$ Hcarry
  iexact Hrest

/-- (D11) **The data directory's root, read off a body before the backend's move** (`dataDirs`' pure facts). -/
theorem dataBodyAt_rootF (L : GooseLocalGS GF) (c : Perennial.EtcdGrove.Robust.DataN)
    (cl : Perennial.EtcdGrove.Robust.DataCl GF) (g : Perennial.EtcdGrove.Robust.DataG) (d : DataAbs) (ph : DataPh)
    (hph : ph.preMove = true) :
    dataBodyAt (hG := ⟨G, atCtx L⟩) c cl g d ph ⊢ ⌜∃ jd, (c.dd, jd) ∈ c.R⌝ := by
  cases ph with
  | first =>
    unfold dataBodyAt
    iintro (⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, -, -, -, -, Hd, -⟩ | HL)
    · iunfold Perennial.EtcdGrove.Robust.dataDirsF at Hd
      icases Hd with ⟨%hd, -⟩
      ipureintro; exact ⟨jd, hd.1⟩
    · iunfold Perennial.EtcdGrove.Robust.dataFirstLeft at HL
      icases HL with ⟨%blank, %jd, %js, %hs, %b, %hp, -⟩
      ipureintro; exact ⟨jd, hp.2.1⟩
  | opened =>
    unfold dataBodyAt
    iintro ⟨%blank, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %b, %x, -, -, -, Hd, -⟩
    iunfold Perennial.EtcdGrove.Robust.dataDirs at Hd
    icases Hd with ⟨%hd, -⟩
    ipureintro; exact ⟨jd, hd.1⟩
  | moved => cases hph
  | run o => cases hph
  | ropen _ _ => cases hph
  | ren j => cases hph
  | live j dur m => cases hph

/-- (D11, H7-d11 2026-12-09) **`compCrash_data` before the backend's move** (`.first`/`.opened`; the non-vacuity witness
of `dataBodyCrashAt` at those sub-states): no spine and no `snapDirKept`; the data directory's root from the body
(`dataBodyAt_rootF`), the tree's crash without the spine (`compCrash_treeF`), `dataBody_crash` at three credits. -/
theorem compCrash_dataF (L L' : GooseLocalGS GF) (h : WalH GF) (hext : h.ext = Sf)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist)
    (c : Perennial.EtcdGrove.Robust.DataN) (cl : Perennial.EtcdGrove.Robust.DataCl GF)
    (g : Perennial.EtcdGrove.Robust.DataG) (d : DataAbs) (ph : DataPh) (hph : ph.preMove = true)
    (hcR : c.R = h.R) (hne : c.dd ≠ h.r) (hr : (h.r, h.jr) ∈ h.R) (hia : WalFs.InArea h.r h.dir go!"wal")
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, Fs.PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hfs : ∃ cx, backend.theFs GF = some cx)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32) :
    ⊢ srvWalKeep (hG := ⟨G, atCtx L⟩) h -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      £ 1 -∗ £ 1 -∗ £ 1 -∗
      dataH (hG := ⟨G, atCtx L⟩) c cl g -∗ dataBodyAt (hG := ⟨G, atCtx L⟩) c cl g d ph -∗
      Perennial.EtcdGrove.Robust.dataUnbornIn (hG := ⟨G, atCtx L⟩) c g ph ={⊤}=∗
      ∃ (W' : WalFs.WalGS GF) (d' : DataAbs) (born : Bool) (D2 : List Fs.Ino),
        (letI := h.ext; letI := h.semOk; letI := h.has;
          iprop(⌜W'.roots = h.R⌝ ∗ WalFs.walCrashWal h.W W' ∗ WalFs.walUnlockedTok (W := W') ∗
            Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.dir) 1 ∗ WalFs.walCrashTok (W := W') ∗
            WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r)) ∗
        ⌜Perennial.EtcdGrove.Robust.dataAbsCrashP ph d d'⌝ ∗ Perennial.EtcdGrove.Robust.dataUnbornOut (hG := ⟨G, atCtx L⟩) c g ph ∗
        Perennial.EtcdGrove.Robust.dataIdle L' c cl born d' ∗
        Perennial.EtcdGrove.Robust.dataCarryAt L' c cl g ph born d' ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D2 true V' := by
  iintro Hk #Hcr #Hos Hrest Hc1 Hc2 Hc3 #HH Hb Hun
  ihave %hjd := dataBodyAt_rootF L c cl g d ph hph $$ Hb
  obtain ⟨jd, hd⟩ := hjd
  rw [hcR] at hd
  imod compCrash_treeF L L' h hext Q hQ V' c jd hcR hd hne hr hia hsd hrb henc $$ Hk Hcr Hos Hrest
    with ⟨%W', %D', %Js, Hw, #Hsh', HJs, Hsn, %hp, Hrest⟩
  obtain ⟨hV2, hwf, hcov, hlk, hD⟩ := hp
  ihave Hkept : iprop(if ph.preMove then iprop(True) else
      snapCrash.snapDirKept (hG := ⟨G, atCtx L⟩) c.R V' (config.snapDirOf c.dd)) $$ []
  · simp only [hph, ↓reduceIte]; ipureintro; trivial
  imod Perennial.EtcdGrove.Robust.dataBody_crash ph Q L L' (D' ++ []) true V' Js c cl g d hA1 hfs hV2 hwf hcov hlk
      hsd hfit hD $$ Hrest Hcr Hsh' Hc1 Hc2 Hc3 HJs Hkept Hsn HH Hb Hun
    with ⟨%d', %born, %D2, %hdc, Hout, Hidle, Hcarry, #Htie, Hrest⟩
  imodintro
  iexists W', d', born, D2 ++ (D' ++ [])
  isplitl [Hw]; · iexact Hw
  isplitr; · ipureintro; exact hdc
  isplitl [Hout]; · iexact Hout
  isplitl [Hidle]; · iexact Hidle
  isplitl [Hcarry]; · iexact Hcarry
  iexact Hrest

end data


end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
