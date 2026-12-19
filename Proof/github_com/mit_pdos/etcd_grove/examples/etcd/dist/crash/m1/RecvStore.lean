/- Lean-first. Recording a received image in the running data and member stores (I-S). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RecvBody
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RecvRecord
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RecvPin

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


private theorem recv_member_mask : (↑memberUN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  have h : (↑dataBN : CoPset) ## ↑memberUN := by
    unfold dataBN memberUN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h q ⟨hn, hq⟩⟩

/-- I-S. A missing file was released or its install still holds the
image. Read the recorded take against the current generation. -/
private theorem recv_taken (L : GooseLocalGS GF) (g : DataGB) (γf : GName)
    (WLb : Nat → IProp GF) (x : Option w64) (hg : gnAtB g γf) (j : w64) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ takeRowB g γf WLb x -∗ rmTB γf WLb j -∗
      takeRowB g γf WLb x ∗ (⌜x = some j⌝ ∨ rmLiveB γf WLb j) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro Hrow #Hrm
  iunfold rmTB at Hrm
  icases Hrm with (#Hl | ⟨%g', %hg', #Ht⟩)
  · iframe Hrow; iright; iexact Hl
  obtain rfl := gnAtB_agree hg' hg
  iunfold takeRowB at Hrow
  icases Hrow with ⟨%T, Ha, #Hr⟩
  iunfold takenB at Ht
  icases Ht with ⟨%Dtake, #Ht⟩
  ihave %hl := ghost_map_lookup $$ Ha Ht
  have hk : T !! j ≠ none := by simp [hl]
  isplitl [Ha]
  · iunfold takeRowB; iexists T; iframe Ha Hr
  iapply Hr $$ %j %hk

/-- I-S. The one credit on the receive path suffices in both cases.
Read the directory certificate for a present file. During a concurrent
install, read the image registry at the install's pin instead. -/
private theorem recv_evidence (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (hg : gnAtB g γf)
    (n : Nat) (d : DA) (ph : BornPh) (j : w64) (hmiss : d.snaps !! uint.nat j = none) (defrag : Bool) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ dataHandB c img L γf WLb g -∗
      snapDirInvB (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) -∗
      snapSaved c.γsd j -∗ £ 1 -∗ takeRowB g γf WLb ph.inst -∗ dataBodyB c eqD L γf g WLb n d ph defrag -∗
      |NC={⊤ \ ↑dataBN}=> (takeRowB g γf WLb ph.inst ∗ dataBodyB c eqD L γf g WLb n d ph defrag ∗
        ((∃ V : backend.Data, □ img L j V ∗ imgPinB g j V) ∨ rmLiveB γf WLb j)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hhand #Hdir #Hsv Hlc Hrow Hb Hnc
  imod recv_dir_later _ _ _ _ j $$ Hdir Hsv Hnc with ⟨Hnc, Hread⟩
  icases Hread with (⟨%V, Hi⟩ | >#Hrm)
  · imod (lc_fupd_elim_later (P := iprop(□ img L j V))) $$ Hlc Hi with #Hi
    imod recv_pin_add c img L γf WLb g j V $$ Hhand Hi with #Hp
    imodintro
    iframe Hnc Hrow Hb
    ileft; iexists V; iframe Hi Hp
  icases recv_taken L g γf WLb ph.inst hg j $$ Hrow Hrm with ⟨Hrow, (%hx | #Hl)⟩
  · icases recv_body_lent c eqD L γf g WLb n d ph j hx hmiss defrag $$ Hb with ⟨Hb, %V, #Hp⟩
    imod recv_pin_read c img L γf WLb g j V $$ Hhand Hp Hlc with #Hi
    imodintro
    iframe Hnc Hrow Hb
    ileft; iexists V; iframe Hi Hp
  imodintro
  iframe Hnc Hrow Hb
  iright; iexact Hl

/-- I-S. A saved index yields the WAL hook at the same data generation.
An existing entry already supports the receipt. Keep its data intact even
if another image is saved at the same index during a live rename. Only
a new entry requires a member update. A release suffices via the floor. -/
theorem recv_store (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (γ : SrvRaft) (RH WH RU FU : IProp GF)
    (id : w64) (γw γc γt γa : GName) (k : Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    img L = srvImageM γ →
    ⊢ memberInvU (skelK γ.cl) RH WH RU FU γ.cl id γw γd γc γt γa -∗ snapAvailR γa k -∗
      dataStoreB c img eqD L g γd γf WLb -∗
      snapDirInvB (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) -∗
      □ (∀ j : w64, snapSaved c.γsd j -∗ £ 1 -∗ |NC={⊤}=> □ bkImage.srvSnapSd c.γsd γf j) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro hImg
  iintro #Hmi #Hav #Hs #Hdir !> %j #Hsv Hlc Hnc
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hg, #Hhand, -⟩
  ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb)
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  iunfold dataRepB at Hi
  icases Hi with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrec, %n, Hn, Hpf, %ph, Hv, Hrow, Hb⟩
  by_cases hj : d.snaps !! uint.nat j ≠ none
  · imod recRowB_record g.γrc γf WLb d d j (gnAtB_rcAtF hg.1) (fun _ h => h) hj $$ Hrec
      with ⟨Hrec, #Hrc⟩
    imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrec Hn Hpf Hv Hrow Hb] with -
    · inext
      iunfold dataRepB
      iexists d
      iframe Hd Hl1 Hl2 Hpv Hrec
      iexists n
      iframe Hn Hpf
      iexists ph
      iframe Hv Hrow Hb
    imodintro
    iframe Hnc
    iintro !>
    iapply srvSnapSd_of_rec c.γsd γf j $$ [$Hrc $Hsv]
  have hmiss : d.snaps !! uint.nat j = none := Classical.byContradiction hj
  let K := match ph.mode with
    | none => iprop(emp)
    | some k => runKeyB (GF := GF) k ph
  ihave Hb : iprop(K ∗ dataBodyB c eqD L γf g WLb n d ph ph.mode.isSome) $$ [Hb]
  · isimp only [bornModeB] at Hb
    cases hm : ph.mode <;> isimp only [hm] at Hb
    · isplitr; · isimp only [K, hm]; iempintro
      iExactEq Hb; rfl
    isimp only [K, hm]; iExactEq Hb; rfl
  icases Hb with ⟨Hkey, Hb⟩
  isimp only [bornTakeRowB] at Hrow
  icases Hrow with ⟨Hrow, Hmark⟩
  imod recv_body_running c eqD L γf g WLb n d ph (img L) (rmTB γf WLb) ph.mode.isSome
    $$ Hdir Hb Hnc with ⟨Hnc, Hb, %hr⟩
  imod recv_evidence c img eqD L g γf WLb hg.1 n d ph j hmiss ph.mode.isSome
    $$ Hhand Hdir Hsv Hlc Hrow Hb Hnc with ⟨Hnc, Hrow, Hb, Hresult⟩
  icases Hresult with (⟨%V, #Hi, #Hp⟩ | #Hl)
  · isimp only [hImg] at Hi
    imod recv_member_record γ RH WH RU FU id γw γd γc γt γa c.γsd γf g hg.1 WLb k j V d
      _ recv_member_mask $$ Hmi Hav Hi Hsv Hd Hrec Hnc with ⟨Hnc, Hd, Hrec, -, #Hsd⟩
    ihave Hb := recv_body_insert c eqD L γf g WLb n d ph hr j V hmiss ph.mode.isSome $$ Hb Hsv Hp
    imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrec Hn Hpf Hv Hrow Hb Hmark Hkey] with -
    · inext
      iunfold dataRepB
      iexists daRecv (uint.nat j) V d
      iframe Hd Hrec
      isimp only [daRecv]
      iframe Hl1 Hl2 Hpv
      iexists n
      iframe Hn Hpf
      iexists ph
      isimp only [bornTakeRowB, bornModeB]
      iframe Hv Hrow Hmark
      isimp only [daRecv] at Hb
      cases hm : ph.mode <;> (try isimp only [hm] at Hb)
      · iExactEq Hb; rfl
      isplitl [Hkey]; · isimp only [K, hm] at Hkey; iexact Hkey
      iExactEq Hb; rfl
    imodintro; iframe Hnc Hsd
  imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrec Hn Hpf Hv Hrow Hb Hmark Hkey] with -
  · inext
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrec
    iexists n
    iframe Hn Hpf
    iexists ph
    isimp only [bornTakeRowB, bornModeB]
    iframe Hv Hrow Hmark
    cases hm : ph.mode <;> (try isimp only [hm] at Hb)
    · iExactEq Hb; rfl
    isplitl [Hkey]; · isimp only [K, hm] at Hkey; iexact Hkey
    iExactEq Hb; rfl
  imodintro
  iframe Hnc
  iintro !>
  iapply rmLiveB_to_srvSnapSd c.γsd γf WLb j $$ Hl

end Perennial.EtcdGrove.etcd_dist.Skel
