/-
Lean-first (no Rocq counterpart).

The proof of `Server` (W3d; `notes/bbolt-etcdapi-proof.md`, §E, "W3a as built"): `WellFormed` decides the
address (an invalid one returns at once); the boot phase's crash promise and its pure fact (`db` names no
directory, `Open.spec`'s `.inv` premise) are copied out of `srvCtx`; `bolt.Open(d.Dir/db)` at the holder
`.inv (some ½) ½ (srvCell ½ ∘ opening)` over `srvOpenAU.law` (`srvOpenAU_hold`), whose post moves the cell
from `opening` to `live` (`srvOpened.law`, with the name's durable promise: the boot promise if `Open` found the
file, `dbNameCrash_created` with `openDur`'s commit if it created it). The server `s` is then built: `s.dir`
read-only, `s.snapMu` a mutex over `snapRes` (the claim on `snap`, `γs`'s half), the key invariant (the
directory's whole call permission, the key token's half, `γs`'s other half), `s.mu` a reader-writer lock over
`srvMuR` (`srvShare … 1` and the path, its reader slots in a level-0 pool: `srvMu`). `net.Listen` at the
address's protocols, then the accept loop: each connection (`accept_rdl_au`: `acceptedS`) is served by a
`serve` goroutine on the thread token its `go` statement gives it (`wp_fork_tok_body`).

Two facts no spec or law gives are isolated as gap lemmas (`gap_dirRoot`, `gap_tmpFits`), see their
docstrings.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Server
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__serve
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.etcdOptions
public import Spec.go_etcd_io.bbolt.Open
public import Spec.net.ListenProto
public import Net.Spec.net.Listener__Accept
public import Net.Proof.net.AtAddr
public import Perennial.Proof.sync.Results
public import Perennial.Proof.ThreadPool
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section helpers
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

/-- **The boot phase's facts, copied out** (`srvBoot_nameCrash` with the phase's pure fact): the name's crash
promise and `db` naming no directory (`Open.spec`'s `.inv` premise). -/
private theorem srvBoot_facts (g : Nat) (sn : SrvNames) (evs : List Ev) (h : Fs.NamesH) :
    srvCtx (GF := GF) g sn ∗ srvCell sn (1 : Qp).half (.boot evs h) ⊢
      |NC={⊤}=> srvCell sn (1 : Qp).half (.boot evs h) ∗ dbNameCrash sn.dir h (· = h.cur !! dbName) ∗
        ⌜∀ J, h.cur !! dbName ≠ some (.dir J)⌝ := by
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, Hcell⟩ Hnc
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_top $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive srvCell
  imod later_exists_except0 $$ Hl with ⟨%evs', Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, >Hc, Hp⟩
  icombine Hcell Hc gives %hcc
  obtain ⟨-, hcc⟩ := hcc
  subst hcc
  unfold srvPhase
  icases Hp with ⟨>%Hb, Hcl, >#HnC, Hf⟩
  imod Hclose $$ [Hg Hc Hcl Hf] with -
  · inext
    iexists evs', δ, SrvCell.boot evs h
    iframe Hg Hc
    dsimp only
    iframe Hcl HnC Hf
    ipureintro; exact Hb
  imodintro
  iframe Hnc Hcell HnC
  ipureintro; exact Hb.2.2

/-- **The claim on `db` after `Open`** at the holder `.inv (some ½) ½ Q`, with its durable crash promise: the
boot promise if `Open` found the file (`dbNameCrash_mono`), the create's commit (`openDur`) if it created it
(`dbNameCrash_created`). -/
private theorem opened_claim (j : Fs.Ino) (h : Fs.NamesH) (oc : Option (Nat × Nat × Fs.Ino)) (i : Fs.Ino)
    (Q : bbolt.BoltName → Fs.Ino → IProp GF) (hci : crIno dbName h oc i) :
    crOut j dbName h (DFrac.own (1 : Qp).half) oc ∗ dbNameCrash j h (· = h.cur !! dbName) ∗
      bbolt.openDur (.inv (some (1 : Qp).half) (1 : Qp).half Q) oc ⊢
      ∃ h' : Fs.NamesH, Fs.osNames j (.only [dbName]) (DFrac.own (1 : Qp).half) h' ∗
        dbNameCrash j h' (· = some (.file i)) ∗ ⌜h'.cur !! dbName = some (.file i)⌝ := by
  rcases oc with _ | ⟨x, s, i'⟩
  · simp only [crOut, crIno] at hci ⊢
    iintro ⟨Hn, #HnC, -⟩
    iexists h
    iframe Hn
    isplitl
    · iapply dbNameCrash_mono j h _ _ (fun v hv => hv.trans hci) $$ HnC
    · ipureintro; exact hci
  · simp only [crOut, crIno, bbolt.openDur] at hci ⊢
    subst hci
    iintro ⟨⟨%hcr, -, Hn⟩, #HnC, #Hx⟩
    iexists h.log x (crEnt j dbName i s) (<[dbName := Fs.Node.file i]> h.cur)
    iframe Hn
    isplitl
    · iapply dbNameCrash_created j h x s i $$ [$HnC $Hx]
    · ipureintro; exact GMap.lookup_insert _ _ _

private theorem dbN_osN : (↑dbN : CoPset) ## ↑Fs.osN := by
  unfold dbN Fs.osN; exact ndot_ne_disjoint nroot (by decide)

end helpers

section helpers2
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **`s.mu`'s resource is fractional**: its shares agree on the open database (the cell's fractions) and on
`s.db` (the field's fractions); the persistent parts are duplicated. -/
private theorem srvMuR_fractional (s : Loc) (g : Nat) (sn : SrvNames) (R : Fs.Roots) (dir : GoString) :
    Fractional (srvMuR (GF := GF) s g sn R dir) := by
  refine ⟨fun p q => ⟨?_, ?_⟩⟩
  · unfold srvMuR srvShare srvCell
    rw [Qp_half_add]
    iintro ⟨%c, ⟨%db, Hp, #Hb, #Hctx, Hc, Hk, %R', %dir', %j', %γs', #Hsa⟩, Hpa⟩
    icases ((fractional_of_dfractional (fun dq => typedPointsto (GF := GF) (sDb s) db dq)).fractional p q).1
      $$ Hp with ⟨Hp1, Hp2⟩
    icases ((ghostVar_fractional (GF := GF) sn.cell (SrvCell.live c)).fractional p.half q.half).1 $$ Hc
      with ⟨Hc1, Hc2⟩
    icases ((ghostVar_fractional (GF := GF) sn.key false).fractional p.half q.half).1 $$ Hk with ⟨Hk1, Hk2⟩
    icases (Fs.osPathS_frac R dir p q sn.dir).1 $$ Hpa with ⟨Hpa1, Hpa2⟩
    isplitl [Hp1 Hc1 Hk1 Hpa1]
    · iexists c; iframe Hpa1; iexists db; iframe Hp1 Hb Hctx Hc1 Hk1; iexists R', dir', j', γs'; iexact Hsa
    · iexists c; iframe Hpa2; iexists db; iframe Hp2 Hb Hctx Hc2 Hk2; iexists R', dir', j', γs'; iexact Hsa
  · unfold srvMuR srvShare srvCell
    rw [Qp_half_add]
    iintro ⟨⟨%c, ⟨%db, Hp1, #Hb, #Hctx, Hc1, Hk1, %R', %dir', %j', %γs', #Hsa⟩, Hpa1⟩,
      ⟨%c2, ⟨%db2, Hp2, -, -, Hc2, Hk2, -⟩, Hpa2⟩⟩
    icombine Hc1 Hc2 gives %hc
    obtain ⟨-, hc⟩ := hc
    injection hc with hc
    subst hc
    icombine Hp1 Hp2 gives %hdb
    have hdb' : db = db2 := by first | exact hdb.2 | exact hdb
    subst hdb'
    iexists c
    isplitr [Hpa1 Hpa2]
    · iexists db
      iframe Hb Hctx
      isplitl [Hp1 Hp2]
      · iapply ((fractional_of_dfractional (fun dq => typedPointsto (GF := GF) (sDb s) db dq)).fractional p q).2
        iframe
      isplitl [Hc1 Hc2]
      · iapply ((ghostVar_fractional (GF := GF) sn.cell (SrvCell.live c)).fractional p.half q.half).2
        iframe
      isplitl [Hk1 Hk2]
      · iapply ((ghostVar_fractional (GF := GF) sn.key false).fractional p.half q.half).2
        iframe
      iexists R', dir', j', γs'; iexact Hsa
    · iapply (Fs.osPathS_frac R dir p q sn.dir).2
      iframe

/-- **Gap (a premise `Server.spec` lacks): the server's directory is a root of the shared tree.** `s.mu`'s
resource holds the directory's path at the whole fraction (`srvMuR … 1`, what `init_RWMutex` takes) and
`s.snapMu`'s another share of it (`snapRes`'s `osPathS R dir (own qd) j`), while `Open` takes a third (at
`srvBoot`'s `dq`); a path with components holds a fraction of each component's claim (`osSpine`), so the three
fit only if the path has no components: `dir` is a root of `R`, whose path is free at any fraction
(`Fs.osPathS_root`). True of the deployment: W4 starts the server at a root directory (`srvGen`'s
`⌜(dir, sn.dir) ∈ R⌝`, `Start.lean`, which `srvCrash.law` keeps), but `srvBoot` (`Server.spec`'s pre) does not
carry it. Proposed fix: `srvBoot sn dir` gains `⌜(dir, sn.dir) ∈ R⌝` beside its `osPathS R dir dq sn.dir`
(both `srvGen0_alloc` and `srvCrash_law_holds` have it: the roots are the same `R`, and `sn'.dir = sn.dir`);
or `srvMuR`'s and `snapRes`'s path shares are made to fit in one (e.g. `srvMuR` at `q * ½`). -/
private theorem gap_dirRoot (R : Fs.Roots) (dir : GoString) (dq : DFrac) (j : Fs.Ino) :
    Fs.osSharedInv (L := hG.goose_localGS) R ∗ Fs.osPathS (L := hG.goose_localGS) R dir dq j ⊢
      ⌜(dir, j) ∈ R⌝ := sorry

/-- **Gap (a premise `Server.spec` lacks): `d.Dir/db.tmp` fits** (`Fs.PathFits`): `srvMu`'s conjunct, which
`server.defrag`'s path calls need (R2 of the defrag spec: "a premise of `srvMu`, which `Server` must discharge: a
statement question with Upamanyu", `server__defrag.lean`). Nothing `Server` runs checks the length of `d.Dir`
(`WellFormed` checks only the address; `Open`'s success gives no `PathFits`), so it holds only of a deployment
whose directory is short enough (`d.Dir` of at most `4096 - 8` bytes, no component over 255 bytes). Proposed
fix: `Server.spec` takes `Fs.PathFits (Fs.child d.Dir' tmpName)` as a pure premise (beside `Fs.FsNoErr`), which
the top level discharges from the deployment's fixed directory. -/
private theorem gap_tmpFits (d : EDeployment) : Fs.PathFits (Fs.child d.Dir' tmpName) := sorry

end helpers2

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem Server.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_opts : etcdOptions.spec (GF := GF) (hG := hG))
    (hOpen : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
      [ReceiptBoundLe GF (2 ^ 63)], bbolt.Open.spec (GF := GF) (hG := hG))
    (hListen : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_Accept : _root_.Perennial.net.Listener.Accept.spec (GF := GF) (hG := hG))
    (wp_serve : server.serve.spec (GF := GF) (hG := hG))
    (hOpenAU : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvOpenAU.law (GF := GF) (hG := hG))
    (hOpened : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvOpened.law (GF := GF) (hG := hG)) :
    Server.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ d g sn h3 hfs
  wp_start as ⟨#Hlog, #Hclk, #Hsrv, Hboot, Haddr⟩
  try wp_auto
  wp_apply wp_WellFormed d as %b %Hb
  try wp_auto
  cases Haok : addrOk d.Server'
  · have hb : b = false := by simp [Hb, Haok]
    subst hb
    try simp only [Bool.not_false]
    try wp_auto
    iapply HΦ
    itrivial
  have hb : b = true := by simp [Hb, Haok]
  subst hb
  try simp only [Bool.not_true]
  try wp_auto
  icases Haddr with (%Hf | #Ha)
  · simp at Hf
  unfold srvBoot
  icases Hboot with ⟨%evs, %h, %R, %dq, %hs, %ht, Hcell, #Hosi, #Hsi, Hpath, Hperm, Hdbc, Hsn, Hsdc, Htm,
    Htdc, Hkey⟩
  iapply (wp_ncfupd _ _ (by rfl))
  unfold ncfupd
  iintro Hnc
  imod srvBoot_facts g sn evs h $$ [$Hsrv $Hcell] Hnc with ⟨Hnc, Hcell, #HnC, %hnd⟩
  imodintro
  iframe Hnc
  ihave #Pbolt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
  · iPkgInit
  wp_apply wp_opts as %opts ⟨Hopts, %hok⟩
  ihave Hopts : bbolt.openOpts (GF := GF) (.inv (some (1 : Qp).half) (1 : Qp).half
      (fun γ i => srvCell sn (1 : Qp).half (.opening γ i))) opts (DFrac.own 1) etcdOptsM $$ [Hopts]
  · unfold bbolt.openOpts; iexact Hopts
  ihave Hau := hOpenAU g sn evs h $$ [$Hsrv $Hcell]
  iunfold dbClaim at Hdbc
  ihave Hhold := srvOpenAU_hold sn evs h $$ [$Hdbc $Hau]
  rw [show (d.Dir' ++ [47#8, 100#8, 98#8] : GoString) = Fs.child d.Dir' dbName from rfl]
  wp_apply (hOpen (.inv (some (1 : Qp).half) (1 : Qp).half (fun γ i => srvCell sn (1 : Qp).half (.opening γ i)))
      dbN 1 R d.Dir' dbName dq sn.dir 1 h (W32 384) opts (DFrac.own 1) etcdOptsM (stEnd evs) (by unfold dbName; decide)
      (by decide) ⟨hfs, hnd, Qp.half_add_half 1⟩)
    $$ [$Pbolt $Hosi $Hsi $Hpath $Hperm $Hhold $Hopts]
    as %db %oerr ⟨-, Hpath, Hperm, %oc, Hco, Hor⟩
  · isplitr
    · ipureintro; exact dbN_osN
    isplitr
    · ipureintro; exact hok
    ileft; ipureintro; rfl
  icases Hor with (⟨%hoe, %γ, %i, ⟨%hns, %hlvl, %hci⟩, #Hdb, #Hino, Hgot, Hdur⟩ | %hoe)
  rotate_left
  · -- `bolt.Open` failed: `Server` returns
    obtain ⟨hne, -⟩ := hoe
    obtain ⟨oei, rfl⟩ : ∃ e, oerr = GoInterface.ok e := by
      cases oerr with
      | nil => exact absurd rfl hne
      | ok e => exact ⟨e, rfl⟩
    try wp_auto
    iapply HΦ
    itrivial
  subst hoe
  ihave Hgot : iprop(bbolt.boltState γ (1 : Qp).half (stEnd evs) ∗ bbolt.boltCloser γ ∗ bbolt.boltSyncs γ ∗
      srvCell sn (1 : Qp).half (.opening γ i)) $$ [Hgot]
  · simp only [bbolt.openGot]; iexact Hgot
  icases Hgot with ⟨Hst, Hcl, #Hsy, Hcell⟩
  ihave Hco : crOut sn.dir dbName h (DFrac.own (1 : Qp).half) oc $$ [Hco]
  · simp only [bbolt.openOut]; iexact Hco
  icases opened_claim sn.dir h oc i _ hci $$ [$Hco $HnC $Hdur] with ⟨%h', Hdbn, #HnC', %hcur⟩
  iapply (wp_ncfupd _ _ (by rfl))
  unfold ncfupd
  iintro Hnc
  ihave Hop := hOpened g sn γ i (stEnd evs) h' ht hlvl hcur
    $$ [$Hsrv $Hcell $Hdbn $HnC' $Htm $Htdc $Hino $Hst $Hcl $Hsy]
  imod Hop $$ Hnc with ⟨Hnc, %c, %hc, Hcell⟩
  imodintro
  iframe Hnc
  obtain ⟨rfl, rfl⟩ := hc
  try wp_auto
  icases typedPointsto_split _ _ _ $$ «$r0» with Hst
  try simp only [TypedPointsto.typedPointstoDef]
  icases Hst with ⟨dir, mu, db, snapMu, -⟩
  -- the server `s` (`«$r0_ptr»`): `s.dir` read-only, the locks and their resources
  ipersist dir
  icases gap_dirRoot R d.Dir' dq sn.dir $$ [$Hsi $Hpath] with %hroot
  iapply fupd_wp
  imod Fs.osPathS_root (E := ⊤) R d.Dir' sn.dir (DFrac.own 1) hroot CoPset.subseteq_top $$ Hsi with Hp1
  imod Fs.osPathS_root (E := ⊤) R d.Dir' sn.dir (DFrac.own 1) hroot CoPset.subseteq_top $$ Hsi with Hp2
  imod (ghostVar_alloc (GF := GF) (none : Option (Nat × Nat))) with ⟨%γs, Hγs⟩
  icases (ghostVar_split_half γs 1 _).1 $$ Hγs with ⟨Hγs1, Hγs2⟩
  icases (ghostVar_split_half sn.key 1 _).1 $$ Hkey with ⟨Hk1, Hk2⟩
  imod inv_alloc keyN ⊤ iprop(
      (Fs.osCallPerm (Fs.callKey R d.Dir') 1 ∗ ghostVar sn.key (1 : Qp).half false ∗
        ghostVar γs (1 : Qp).half (none : Option (Nat × Nat))) ∨
      (ghostVar sn.key (1 : Qp).half true ∗ ghostVar γs (1 : Qp).half (none : Option (Nat × Nat))) ∨
      (∃ r : Qp, ghostVar sn.key (1 : Qp).half false ∗ ghostVar sn.key r false ∗
        ghostVar γs (1 : Qp).half (some (qpCode r)))) $$ [Hperm Hk1 Hγs1] with #Hkinv
  · inext; ileft; iframe
  ihave #HkeyInv : keyInv (GF := GF) sn R d.Dir' γs $$ []
  · unfold keyInv; iexact Hkinv
  imod sync.init_Mutex (snapRes (GF := GF) R d.Dir' sn.dir γs) ⊤ (sSnapMu «$r0_ptr») $$ snapMu
    [Hsn Hsdc Hp2 Hγs2] with #Hsm
  · inext; unfold snapRes; iexists hs, 1; iframe
  ihave #Hsa : srvSnapAt (GF := GF) «$r0_ptr» sn R d.Dir' sn.dir γs $$ []
  · unfold srvSnapAt; iframe dir Hosi Hsi HkeyInv Hsm
  haveI := srvMuR_fractional (GF := GF) «$r0_ptr» g sn R d.Dir'
  imod sync.init_RWMutex (srvMuR (GF := GF) «$r0_ptr» g sn R d.Dir') (E := ⊤) (sMu «$r0_ptr»)
    $$ [db Hcell Hk2 Hp1] mu with Hrs
  · inext
    unfold srvMuR srvShare srvGenCtx
    iexists c
    iframe Hp1
    iexists db
    iframe db Hdb Hsrv Hlog Hclk Hsy Hino Hcell Hk2
    isplitr
    · ipureintro; exact ⟨hns, hlvl⟩
    iexists R, d.Dir', sn.dir, γs; iexact Hsa
  icases sync.ownRWMutex_slots_guard _ _ $$ Hrs with ⟨Hrs, #Hguard⟩
  imod threadPool.initL srvMuN 0 _ ⊤ _
    (sync.threadBound_le_actualMaxReaders (ThreadBoundLe.le_of (GF := GF) (2 ^ 30 - 1) (by decide)))
    $$ Hrs with ⟨%γp, #Hpool⟩
  ihave #Hmu : srvMu (GF := GF) «$r0_ptr» g sn $$ []
  · unfold srvMu
    iexists R, d.Dir', sn.dir, γs
    iframe dir Hsi Hguard Hsa
    isplitr
    · ipureintro; exact gap_tmpFits d
    iexists γp; iexact Hpool
  ihave #Hsnap : srvSnap (GF := GF) «$r0_ptr» $$ []
  · unfold srvSnap; iexists sn, R, d.Dir', sn.dir, γs; iexact Hsa
  imodintro
  -- `net.Listen` at the address's protocols
  ihave #Pnet : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  ihave #Ha' := Ha
  iunfold etcdapiAddr at Ha'
  icases Ha' with ⟨#Hap, #Hslots⟩
  wp_apply hListen go!"tcp" d.Server' reqP ansP $$ [$Pnet $Hap] as %li %lerr Hl
  · ipureintro; rfl
  icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
  rotate_left
  · -- `Listen` failed: `Server` returns
    obtain ⟨ei, rfl⟩ : ∃ e, lerr = GoInterface.ok e := by
      cases lerr with
      | nil => exact absurd rfl Hle
      | ok e => exact ⟨e, rfl⟩
    try wp_auto
    iapply HΦ
    itrivial
  subst Hle
  try wp_auto
  iunfold netListenerOpen at Hlo
  icases Hlo with ⟨%hX, %t, %lv, %x, %Hli, #Hlt, Hlis, #Hla⟩
  subst Hli
  try wp_auto
  -- the accept loop: its invariant the listener
  ihave HI : ("Hlis" ∷ netLis (extLocalGS netExt (L := hG.goose_localGS)) lv d.Server' true : IProp GF)
    $$ [Hlis]
  · iexact Hlis
  wp_for HI
  wp_apply (_root_.Perennial.net.Listener.Accept.spec_addrOk wp_Accept) t lv x d.Server'
      (fun _ => netLis (extLocalGS netExt (L := hG.goose_localGS)) lv d.Server' true)
      (fun cn => iprop(netLis (extLocalGS netExt (L := hG.goose_localGS)) lv d.Server' true ∗
        connEnd (Gg := hG.goose_globalGS) cn true ansP reqP [] [] ∗ connFresh (Gg := hG.goose_globalGS) cn true ∗
          rdlTok (Gg := hG.goose_globalGS) cn true false))
      $$ [Hlis]
    as %cv %err (⟨%Herr, %cn, #Hc, Hlis, Hend, Hfresh, Hrdl⟩ | ⟨%k, Hlis, #Herr⟩)
  · iframe Hlt Hla
    iapply accept_rdl_au d.Server' reqP ansP _ lv true $$ Hap Hlis
  · -- a connection: `go s.serve(c)`, on the thread token of its own goroutine
    subst Herr
    try wp_auto
    wp_apply wp_fork_tok_body $$ [Hend Hfresh Hrdl]
    · iintro Htt
      try wp_auto
      wp_apply wp_serve «$r0_ptr» g sn cv d.Server' h3 hfs $$ [Hend Hfresh Hrdl Htt] as Htt
      · iframe Htt Hmu Hsnap Ha
        unfold acceptedS
        iexists cn
        iframe Hc Hend Hfresh Hrdl
      iframe Htt
      ipureintro; simp
    try wp_auto
    wp_for_post
    iframe
  · -- a failure, of either kind: go on
    icases _root_.Perennial.net.resErr_netErr _ _ _ _ _ _ _ $$ Herr with %Herr'
    obtain ⟨pe, rfl⟩ := Herr'.2 (by simp)
    try wp_auto
    wp_for_post
    iframe

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
