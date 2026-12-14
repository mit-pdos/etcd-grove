/- I-W, I-R. The WAL half of recovery at the actual X04 member. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOpenPins
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCrashW33
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageKRFHolds
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalFloorNz

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

/-- I-W. W33 selects W24 at this member. The other choices are untouched. -/
def pinInputs (a : Inputs) : Inputs :=
  { a with lb := fun L γf j =>
      walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j }

private theorem spine_ctx (L : GooseLocalGS etcdDistGF) (a : WalA etcdDistGF)
    (j : Fs.Ino) (cs : List GoString) (dq : DFrac) (j' : Fs.Ino) :
    letI := a.ext; letI := a.semOk; letI := a.has;
    Fs.osSpine (L := atCtx L) j cs dq j' = Fs.osSpine (L := L) j cs dq j' := by
  letI := a.ext; letI := a.semOk; letI := a.has
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    simp only [Fs.osSpine, ih]
    rfl

private theorem area_ctx (L : GooseLocalGS etcdDistGF) (a : WalA etcdDistGF) (ℓ : WalU.WalLoc) :
    WalU.walAreaRest (hG := ⟨G, L⟩) a ℓ = WalU.walAreaRest (hG := ⟨G, atCtx L⟩) a ℓ := by
  letI := a.ext; letI := a.semOk; letI := a.has
  dsimp only [WalU.walAreaRest, walAreaFreshAK, Perennial.EtcdGrove.Robust.walAreaInv,
    WalFs.walAreaOk, WalFs.walInv, WalFs.walInvBody, WalFs.walNamesRes, Fs.osPathS]
  simp only [spine_ctx L a]
  rfl

/-- I-W. At a saved cut the closed files have no local Go values.
Reduce the saved case before comparing the two heap contexts. -/
private theorem rest_saved_ctx (L : GooseLocalGS etcdDistGF) (ℓ : WalU.WalLoc)
    (w : WalAbs) (hs : walSavedAbs w) :
    WalU.walRestW (hG := ⟨G, L⟩) ℓ w = WalU.walRestW (hG := ⟨G, atCtx L⟩) ℓ w := by
  rcases w with _ | ⟨md, _ | ⟨s, H⟩, m⟩
  · cases hs
  · cases hs
  simp only [WalU.walRestW, area_ctx L, WalU.walRestRep, walFilesK]

/-- I-W. (WAL lead 64) The member's at-rest WAL of a saved WAL reads no local Go values. -/
private theorem restWM_saved_ctx (L : GooseLocalGS etcdDistGF) (ℓ : WalU.WalLoc) (cl : Cluster)
    (QF : GName → w64 → IProp etcdDistGF) (γT : GName) (w : WalAbs) (hs : walSavedAbs w) :
    walRestWM (hG := ⟨G, L⟩) ℓ cl QF γT w = walRestWM (hG := ⟨G, atCtx L⟩) ℓ cl QF γT w := by
  rcases w with _ | ⟨md, _ | ⟨s, H⟩, m⟩
  · cases hs
  · cases hs
  simp only [walRestWM, area_ctx L]
  rfl

/-- I-W. (WAL lead 64, WAL lead 81) `walRestW_pins` at the representation with its history and incarnation named. -/
private theorem walRestRepHI_pins (L : GooseLocalGS etcdDistGF) (a : WalA etcdDistGF) (iw : Nat) (Hc : WalHist) (cl : Cluster) (w : WalAbs) (d : DA)
    (x : DiskImage) (m : Perennial.EtcdGrove.Skel.Model.MemberDur skelP)
    (hs : walSavedAbs w) (hm : recover skelP (walOf w) (dataAOf d) = some m)
    (hx : recRelSkel (.image x) m) (hf : walReadFacts x.σ) :
    walRestRepHI a iw Hc w ⊢ ⌜w.contents? = some x.σ⌝ ∗ walRestRepHI a iw Hc w := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro Hrep
  ihave Hrep := walRestRepHI_at a iw Hc w hs $$ Hrep
  icases walRestRepAt_facts a iw Hc w $$ Hrep with ⟨%hr, Hrep⟩
  isplitr
  · ipureintro
    obtain ⟨σ, he, hf'⟩ := hr
    have h := protoRel_skelK (GF := etcdDistGF) cl w d m hm
    rw [he] at h
    obtain ⟨D, hd⟩ := h x.S
    change m = .image (rsOf σ) (dataOf D) at hd
    rw [hd] at hx
    rw [recRelSkel_pins hx hf hf']
    exact he
  iapply walRestRepAt_HI a iw Hc w $$ Hrep

/-- I-W. The recovered abstract state identifies the original read at
the immutable raw history, including after silent operations. -/
private theorem original_read (w : WalAbs) (Hs : WalHist) (σ : StorContents)
    (ha : ∃ md, w = Perennial.EtcdGrove.Robust.walAbsOfHist md Hs Hs.length)
    (hr : w.contents? = some σ) :
    Perennial.EtcdGrove.Robust.walNz Hs ≠ [] ∧ (walRead Hs).getD walFresh = σ := by
  obtain ⟨md, rfl⟩ := ha
  open Perennial.EtcdGrove.Robust in
    change (walReadsOf Hs).getLast? = some σ at hr
  have hnz : Perennial.EtcdGrove.Robust.walNz Hs ≠ [] := by
    intro he
    simp [Perennial.EtcdGrove.Robust.walReadsOf, he, Perennial.EtcdGrove.Robust.walReadsOfOps] at hr
  refine ⟨hnz, ?_⟩
  have hpos := List.length_pos_iff.mpr hnz
  open Perennial.EtcdGrove.Robust in
    rw [walReadsOf, List.getLast?_eq_getElem?, walReadsOfOps_length, walReadsOfOps_getElem?, ite_eq_left (by omega),
      Nat.sub_add_cancel hpos, List.take_length, walRead_walNz] at hr
  exact Option.some.inj hr

/-- I-W, I-R. W33. One store owns the state, with both the recovered and the live bounds
tied to its boot commit. One external credit opens the store on crash. -/
theorem walOpen (a : Inputs) :
    let R := member c d bl i (pinInputs a)
    ∀ (L : GooseLocalGS etcdDistGF) (E : CoPset) (γd γf : GName) (w : WalAbs) (d : DA) (C : List R.K.P.Ent)
      (A : List Nat) (x : DiskImage) (m : Skel.Model.MemberDur R.K.P),
    ¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (Perennial.EtcdGrove.Skel.Model.hist (R.K.αw w)) → WOk C (R.K.αw w) A →
    recover R.K.P (R.K.αw w) (R.K.αd d) = some m → R.RecRel (.image x) m →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ R.RestW L w -∗ R.K.Clb C -∗ (□ ∀ j, ⌜j ∈ A⌝ → R.SD L γd γf j) -∗ R.WB L γf w -∗ R.PinT L γf -∗ R.ProtoP L (.image x) ={E}=∗
      ∃ γw γr WK tokW, ⌜Persistent WK ∧ ImgR.walCrash R L (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) WK tokW⌝ ∗
        R.WH L γw ∗ R.RH L γw γr ∗ WK ∗ tokW ∗ R.CodeW L γw γf ∗ R.CodeR L γw (.image x) := by
  intro R L E γd γf w dd C A x m hn hw hm hx
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let cl := (memberClD c d bl).γ.cl
  let id := memberIdD d i
  let ℓ := memberWalLoc (memberNameD d i)
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  have hs := walSavedAbs_of_notBlank (w := w) hn
  dsimp only [R, member, ImgR.ofParts, parts, memberParts, extra, realExtra, WalU.RestW,
    skelK, pinInputs, realSD]
  iintro ⟨Hrest, %hbootSaved⟩ HC Hsd #Hboot ⟨Hpend, #Hfm⟩ Hproto
  imod realE_raftOpenS c d bl i L E x $$ Hproto with
    ⟨%γr, %xc, HS, Hct, #Hrows, #Himg, Hcode, Hrh⟩
  ihave #Hcl : isCluster cl srvClusterN $$ []
  · iunfold memberRowsD at Hrows
    icases Hrows with ⟨HbootG, -⟩
    iapply nodeBootG_cluster cl srvClusterN (memberClD c d bl).ps (memberClD c d bl).ctxs id (memberClD c d bl).bl $$ HbootG
  -- (WAL lead 64) the member's snapshot location, from its rows (`memberDataNU`'s `γsd` is its value)
  ihave %hrow : ⌜(∃ γd, (memberClD c d bl).γ.snapLoc id = some γd)⌝ $$ []
  · iunfold memberRowsD at Hrows
    icases Hrows with ⟨-, %hr, -⟩
    ipureintro; exact hr.1
  have hloc : (memberClD c d bl).γ.snapLoc id = some (memberDataNU c d bl i).γsd := by
    obtain ⟨γs, h⟩ := hrow
    change (memberClD c d bl).γ.snapLoc id = some (((memberClD c d bl).γ.snapLoc (memberIdD d i)).getD 0)
    change (memberClD c d bl).γ.snapLoc (memberIdD d i) = some γs at h
    rw [h]; rfl
  ihave #Hci : Perennial.EtcdGrove.wal.crashImageR cl x.S x.σ $$ []
  · iExactEq Himg; rfl
  ihave Hbox : □ Perennial.EtcdGrove.wal.crashImageR cl x.S x.σ $$ []
  · imodintro; iexact Hci
  ihave Hrest0 : walRestWM (hG := ⟨G, atCtx L⟩) ℓ cl (qfM c d bl i L) (c.tornF id) w $$ [Hrest]
  · iExactEq Hrest; exact restWM_saved_ctx L ℓ cl (qfM c d bl i L) (c.tornF id) w hs
  iunfold walRestWM at Hrest0
  icases Hrest0 with ⟨%area, %Hs, %iw, Har, Hrep, Hfl, Hrec0⟩
  icases Hrec0 $$ %hs with ⟨#Hrec, #Hdg, -⟩
  icases crashK.crashImageR_facts cl x.S x.σ $$ Hci with ⟨-, %hf⟩
  icases walRestRepHI_pins (L := L) area iw Hs cl w dd x m hs hm hx hf $$ Hrep with ⟨%hr, Hrep⟩
  ihave HrepA := walRestRepHI_at area iw Hs w hs $$ Hrep
  icases walRestRepAt_read area iw Hs w $$ HrepA with ⟨%hrd, HrepA⟩
  ihave Hrep := walRestRepAt_HI area iw Hs w $$ HrepA
  imod mono_nat_own_alloc (GF := etcdDistGF) x.σ.commit with ⟨%γb, Hb, #Hlb⟩
  imod storeR_allocW33R (sloc := (memberClD c d bl).γ.snapLoc id) ℓ area Hs cl id sd (qfM c d bl i L) γd γf w x.S x.σ C A E
    hs hr hbootSaved hw γb xc iw (c.tornF id) $$ Hb Har Hrep Hfl Hrec Hdg HC Hsd HS Hbox with
      ⟨%γw, #Hbind, Habs, Hwh, Htk, #HsdAt, #Hinv, #Hkeep, Hfresh, Halloc, #Hsrec,
        %n, Hpin, #Hhist, #Htorn, %ha, Hcf, %γm, #Hnm⟩
  have hread : walRead Hs = some x.σ := by
    obtain ⟨σ1, h1⟩ := Option.isSome_iff_exists.1 hrd.2
    obtain ⟨md, hmd⟩ := ha
    have hhr := hr
    rw [hmd, Robust.walAbsOfHist_contents md _ hrd.1 h1] at hhr
    rw [h1, hhr]
  ihave #Hlb0 : rnCommitLb γb x.σ.commit $$ []
  · iExactEq Hlb; rfl
<<<<<<< HEAD
  ihave #Hboot' : walBootPin (GF := etcdDistGF) γf w $$ [Hboot]
  · iExactEq Hboot; rfl
  -- (I-W; WAL lead 84) the restart's floor-raise witness, by the boot arm at the open's full history
  ihave #Hfz : floorNz (GF := etcdDistGF) γf $$ []
  · obtain ⟨hnz0, -⟩ := original_read w Hs x.σ ha hr
    obtain ⟨md, he⟩ := ha
    iapply (floorNz_restart (GF := etcdDistGF) γf (md := md) hnz0)
    rw [← he]
    iexact Hboot'
  imod walLbF_set (σ := x.σ) (w := w) hw hr γf γw γb $$ Hboot' Hlb0 Hpend with ⟨#Hslot, #Hconvert, -⟩
  ihave #Hat := histSR_histAtR γw Hs x.S $$ Hhist
  let WK : IProp etcdDistGF :=
    iprop(memberRowsD c d bl i ∗ storeInvR area γw cl id sd ((memberClD c d bl).γ.snapLoc id) ∗ WalU.walAreaKeepU ℓ area ∗
      storeBindR γw γb xc ∗ isCluster cl srvClusterN ∗ (□ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb γb j))
=======
  imod walLbF_set (σ := x.σ) (w := w) hw hr γf γw γb $$ Hboot Hlb0 Hpend with ⟨#Hslot, #Hconvert⟩
  -- (WAL lead 64) the member's conversions at this generation's floor `γf` (`floorMem` from `PinT`)
  ihave #Hcv : walPreConvR sd ((memberClD c d bl).γ.snapLoc id) (qfM c d bl i L) $$ []
  · iunfold walPreConvR
    iexists γf
    isplitr
    · imodintro
      iintro %j Hj
      iunfold qfM
      iunfold memberQF
      ileft
      iframe Hj
      iExactEq Hfm; rfl
    isplitr
    · imodintro
      iintro %γd' %j %hγ Hj
      rw [hloc] at hγ
      cases hγ
      iunfold qfM
      iunfold memberQF
      iright
      iexact Hj
    · ipureintro; exact ⟨_, hloc⟩
  ihave #Hat := histSR_histAtR γw Hs x.S $$ Hhist
  let WK : IProp etcdDistGF :=
    iprop(memberRowsD c d bl i ∗ storeInvR area γw cl id sd ((memberClD c d bl).γ.snapLoc id) ∗ WalU.walAreaKeepU ℓ area ∗
      storeBindR γw γb xc ∗ isCluster cl srvClusterN ∗ (□ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb γb j) ∗
      storeRecR area γw cl (qfM c d bl i L) ∗ walPreConvR sd ((memberClD c d bl).γ.snapLoc id) (qfM c d bl i L) ∗
      (∃ γm, tornNmR γw (c.tornF id) γm))
>>>>>>> a928023f28e
  let tokW : IProp etcdDistGF := iprop(token (WalU.auxOf γw).1 ∗ nodeCrashTok cl id xc)
  imodintro
  iexists γw, γr, WK, tokW
  isplitr
  · ipureintro
    refine ⟨by unfold WK; infer_instance, ?_⟩
    intro L' Q V' hL' hQ
    have hctx' : atCtx L' = L' := by unfold atCtx; rw [← hL']
    dsimp only [walKeep_crash.spec, WK, tokW, member, ImgR.ofParts, parts, memberParts, extra, realExtra, WalU.RestW, pinInputs, realSD]
    iintro ⟨#Hmem, Hk⟩ Htok HCW Hcr
    ihave HCW0 : Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L') $$ [HCW]
    · iExactEq HCW; rw [hctx']; rfl
<<<<<<< HEAD
    imod walKeep_crashR_img L L' ℓ Q hQ V' area γw γb xc cl id sd (walLbF (P := skelP) walOf γf) (floorNz γf) $$
      Hk Htok HCW0 Hcr with ⟨%w1, %w2, %C', %A', %h, Hlb', Hcert, Hbounds, Hhn, Hrest', Hpx, Hcd⟩
=======
    imod walKeep_crashR_imgR L L' ℓ Q hQ V' area γw γb xc cl id sd ((memberClD c d bl).γ.snapLoc id)
      (walLbF (P := skelP) walOf γf) (qfM c d bl i L) (c.tornF id) $$
      Hk Htok HCW0 Hcr with ⟨%w1, %w2, %C', %A', %h, Hlb', Hcert, Hbounds, Hrest', Hpx, Hcd⟩
>>>>>>> a928023f28e
    imodintro
    iexists w1, w2, C', A'
    isplitr
    · ipureintro; exact h
    isplitl [Hlb']
    · iExactEq Hlb'; rfl
    isplitl [Hcert]
    · iExactEq Hcert; rfl
    isplitl [Hbounds]
    · iExactEq Hbounds; rfl
    isplitl [Hhn]
    · iExactEq Hhn; rfl
    isplitl [Hrest']
    · icases Hrest' with ⟨Hr, %hsb⟩
      isplitl [Hr]
      · iExactEq Hr; rw [hctx']; rfl
      · ipureintro; exact hsb
    isplitl [Hpx]
    · unfold realProtoX
      isplitl [Hpx]
      · iExactEq Hpx; rfl
      · iexact Hmem
    · iExactEq Hcd; rfl
  isplitl [Hwh]
  · iExactEq Hwh; rfl
  isplitl [Hrh]
  · ispecialize Hrh $$ %γw; iExactEq Hrh; rfl
  isplitr
  · unfold WK
    iframe Hrows Hinv Hkeep Hbind Hcl Hconvert Hsrec Hcv
    iexists γm; iexact Hnm
  isplitl [Htk Hct]
  · unfold tokW
    iframe Htk Hct
  isplitr [Hcode]
  · unfold codeW
    isplitr [Halloc]
    · iexists n
      unfold walCodeRC
      iexists area
      iframe Hinv Hkeep Hfresh Hpin
      isplitl [Habs]
      · obtain ⟨md, he⟩ := ha
        iexists Hs, md
        isimp only [he] at Habs
        iframe Habs
        imodintro; iexact Hat
      · isplitr
        · imodintro; iexact Htorn
        isplitr
        · imodintro; iexact Hsrec
        iexact Hcf
    · iframe Halloc
      iexists Hs, x.S, γb, xc
      obtain ⟨hnz, hσ⟩ := original_read w Hs x.σ ha hr
      iframe Hhist
      isplitr
      · ipureintro; exact hnz
      isplitr
      · rw [hσ]; iExactEq Hci; rfl
<<<<<<< HEAD
      iframe Hbind Hslot Hconvert Hrows Hfz
      iexists γd; iexact HsdAt
=======
      iframe Hbind Hslot
      isplitr
      · isplitr
        · rw [hσ]; iexact Hlb0
        · ipureintro
          rw [hσ]
          exact hread
      iframe Hconvert Hrows
      isplitr
      · iexists γd; iexact HsdAt
      isplitr
      · iexists γm; iExactEq Hnm; rfl
      iexists w; iexact Hboot
>>>>>>> a928023f28e
  · unfold realCodeR
    iexists γb, xc
    isplitr
    · iExactEq Hbind; rfl
    isplitl [Hcode]
    · iExactEq Hcode; rfl
    iExactEq Himg; rfl

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
