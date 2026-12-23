/- Offline restore starts with an empty data directory. Both member and
member/snap are created by the same CreateDirAll call. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotDestinationLinked

@[expose] public section
noncomputable section
namespace Perennial
namespace Fs
open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

private theorem belowMissing {st : OsState} {p c : GoString} (hr : RootsOk st.fs.roots)
    (hp : PathIn st.fs.roots p) (hc : NameOk c) (hn : st.lookup p = none) :
    st.lookup (child p c) = none := by
  obtain ⟨r, j, cs, hm, hcs, rfl⟩ := hp
  rw [lookup_joinPath hr hm hcs] at hn
  rw [← joinPath_snoc, lookup_joinPath hr hm (by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hcs x hx
    · simp at hx; subst hx; exact hc), walk_snoc, hn]
  rfl

private theorem belowKey {R : Roots} {p c : GoString} (hr : RootsOk R)
    (hp : PathIn R p) : callKey R (child p c) = callKey R p := by
  obtain ⟨r, j, cs, hm, -, rfl⟩ := hp
  rw [← joinPath_snoc, callKey_joinPath hr hm, callKey_joinPath hr hm]

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}


private theorem wp_openBelow (R : Roots) (d b c : GoString) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (k s0 : Nat) (q : Qp) (fl : w64) (hfl : OpenFlagsOk fl.toNat)
    (hcr : fl.toNat / O_CREAT % 2 = 0) (htr : fl.toNat / O_TRUNC % 2 = 0) (hb : NameOk b) (hc : NameOk c)
    (hN : N.Mem b) (hi : h.cur !! b = none) (hE : ↑osN ⊆ E) (hE' : ↑osShN ⊆ E)
    (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osSharedInv (L := L) R -∗ osPathS (L := L) R d dq j -∗
      osNames (L := L) j N dqn h -∗ osCallS (L := L) k s0 (child (child d b) c) q -∗
      (∀ e : w64, ⌜e ≠ 0⌝ -∗ osCallPerm (L := L) (callKey R d) q -∗ osPathS (L := L) R d dq j -∗
        osNames (L := L) j N dqn h -∗ Φ (PairV (#(-1 : w64)) (#e))) -∗
      WP (ExternalOp fsExt.name "Open" (Val (PairV (osTokV k) (PairV (#(child (child d b) c)) (#fl)))))
        @ s; E {{ Φ }} := by
  have htr' : decide ((fl.toNat / O_TRUNC) % 2 = 1) = false := by simp [htr]
  have hcr' : decide ((fl.toNat / O_CREAT) % 2 = 1) = false := by simp [hcr]
  have htree (st : OsState) (hp : PathNames st d j N h) : PathIn st.fs.roots (child d b) := by
    obtain ⟨rj, hm, cs, -, hcs, he⟩ := treeName_child hp.1 hb
    exact ⟨rj.1, rj.2, cs, hm, hcs, he⟩
  have hprog : ∀ st, FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child (child d b) c) →
      PathNames st d j N h →
      ∃ e', IsFsStep "Open" (PairV (osTokV k) (PairV (#(child (child d b) c)) (#fl))) st e'
        (st.metaEnd k) :=
    fun st _ _ hcall hp => ⟨_, .inl ⟨child (child d b) c, fl, k, s0, rfl, pathIn_treePath (pathIn_child (htree st hp) hc), .inl hfl,
      hcall, fun h => absurd h (by simp [htr']), .inr ⟨1, by decide, fun h => absurd h (by decide), rfl, .inl rfl⟩⟩⟩
  have hpost : ∀ st e' st', FsTreeWf st → st.fs.roots = R → st.proc.calls !! k = some (s0, child (child d b) c) →
      PathNames st d j N h →
      IsFsStep "Open" (PairV (osTokV k) (PairV (#(child (child d b) c)) (#fl))) st e' st' →
      st' = st.metaEnd k ∧ ∃ w, e' = Val w ∧ ∃ e : w64, e ≠ 0 ∧ w = PairV (#(-1 : w64)) (#e) := by
    intro st e' st' hw _ _ hp Hst
    have hl : (st.metaEnd k).lookup (child (child d b) c) = none := by
      show st.lookup (child (child d b) c) = none
      apply belowMissing hw.roots (htree st hp) hc
      rw [pathNames_child hw hp hb hN]; exact hi
    simp only [IsFsStep] at Hst
    replace Hst := open_inTree Hst (pathIn_treePath (pathIn_child (htree st hp) hc))
    obtain ⟨p', fl', k', s', hv, -, -, -, -, hres⟩ := Hst
    obtain ⟨rfl, rfl, rfl⟩ := tokPathFl_inj hv
    rcases hres with ⟨-, -, st1, tgt, fd, hoe, -⟩ | ⟨e, he0, -, rfl, hst'⟩
    · simp only [OpenEffect, hl, hcr', Bool.false_eq_true, false_and] at hoe
    · rcases hst' with rfl | ⟨-, tgt, hoe⟩
      · exact ⟨rfl, _, rfl, e, he0, rfl⟩
      · simp only [OpenEffect, hl, hcr', Bool.false_eq_true, false_and] at hoe
  iintro #Hinv #Hsi Hp Hn Hk HΦ
  iapply wp_callEndS "Open" _ (by simp [val.isPanic]) R k s0 (child (child d b) c) q
    iprop(osPathS (L := L) R d dq j ∗ osNames (L := L) j N dqn h)
    (fun st => PathNames st d j N h)
    (fun w => ∃ e : w64, e ≠ 0 ∧ w = PairV (#(-1 : w64)) (#e))
    (fun st Γn hR hcoh => pathNames_of R d dq j _ dqn h st Γn hR hcoh) hprog hpost hE hE' Φ
    $$ Hinv Hsi [Hp Hn] Hk
  · isplitl [Hp]
    · iexact Hp
    · iexact Hn
  iintro %w %hW Hq ⟨Hp, Hn⟩
  obtain ⟨e, he, rfl⟩ := hW
  icases osPathS_pathIn_keep R d dq j $$ Hp with ⟨%hpi, Hp⟩
  ihave Hq := osCallPerm_congr q (belowKey (c := c) hpi.1 (pathIn_child hpi.2 hb)) $$ Hq
  icases osCallPerm_unchild R d b _ _ _ $$ Hp Hq with ⟨Hp, Hq⟩
  iapply HΦ $$ %e %he Hq Hp Hn

end specs
end Fs
namespace EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [os.Assumptions]

private theorem wp_statModelBelow (op d b c : GoString) (R : Roots) (j : Ino) (N : NameSet)
    (dq dqn : DFrac) (h : NamesH) (qc : Qp) (hb : NameOk b) (hc : NameOk c) (hN : N.Mem b)
    (hi : h.cur !! b = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc }}
      (App (App (Val (@! os.modelStat)) (Val #op)) (Val #(child (child d b) c)))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R d dq j ∗
        osNames j N dqn h ∗ osCallPerm (callKey R d) qc ∗ ⌜err ≠ interface.nil⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  imod osLogLb_0 with #Hlb
  icases osPathS_pathIn_keep R d dq j $$ Hp with ⟨%hpin, Hp⟩
  try wp_auto
  wp_stub os.fsPathKind.impl
  wp_apply wp_osPathKindS R (child (child d b) c) (pathIn_child (pathIn_child hpin.2 hb) hc) CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi as %k %hk
  have hk2 : k ≠ W64 2 := by rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  try wp_auto
  try rw [decide_eq_false hk2]
  try wp_auto
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  ihave Hperm := osCallPerm_congr qc (belowKey (c := c) hpin.1 (pathIn_child hpin.2 hb)).symm $$ Hperm
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  wp_apply wp_openBelow R d b c j N dq dqn h t s0 qc (W64 0x80000)
    (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) (by decide) hb hc hN hi CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk
    as %e %he Hperm Hp Hn
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ Hperm Hp Hn HΦ [$] [$] [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  rw [decide_eq_false (show e ≠ W64 0 from he)]
  try wp_auto
  wp_apply os.modelErrno.wp_proof
  try wp_auto
  wp_apply os.modelPathError.wp_proof
  iintro %pe
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe
  ipureintro; intro hbad; cases hbad

private theorem wp_statBelow (d b c : GoString) (R : Roots) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (qc : Qp) (hb : NameOk b) (hc : NameOk c) (hN : N.Mem b) (hi : h.cur !! b = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc }}
      (App (Val (@! os.Stat)) (Val #(child (child d b) c)))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R d dq j ∗
        osNames j N dqn h ∗ osCallPerm (callKey R d) qc ∗ ⌜err ≠ interface.nil⌝ }} := by
  wp_start as Hpre
  try wp_auto
  wp_apply wp_statModelBelow _ d b c R j N dq dqn h qc hb hc hN hi $$ Hpre as %fi %err Hpost
  try wp_auto
  iapply HΦ
  iexact Hpost

/-- Use the entire name claim as the two halves required by Mkdir.
The recursive call creates member. The final syscall creates snap. -/
private theorem wp_mkOne (recCall : Bool) (d b : GoString) (R : Roots) (j : Ino) (qd : Qp)
    (h : NamesH) (hb : NameOk b) (hn : h.cur !! b = none) (hne : FsNoErr)
    (hf : PathFits (child d b)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
        osCallPerm (callKey R d) 1 ∗ osNames j (.only [b]) (DFrac.own 1) h }}
      (App (App (Val (if recCall then (@! os.MkdirAll) else (@! os.Mkdir))) (Val #(child d b))) (Val #(W32 448)))
    {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
        ∃ (J : Ino) (hp hJ : NamesH), osNames j (.only [b]) (.own 1) hp ∗
          osNames J (.except []) (.own 1) hJ ∗ ⌜hp.cur !! b = some (.dir J) ∧ hJ.cur = ∅⌝ }} := by
  let q := (1 : Qp).half
  let Q := fun o => iprop(mkOutN (GF := GF) j (.only [b]) b h (DFrac.own q) o ∗ mkNew o)
  have hcall :
      {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
          osCallPerm (callKey R d) 1 ∗ osNames j (.only [b]) (DFrac.own q) h ∗
          osAUnc (osNames j (.only [b]) (DFrac.own q) h) Q Q }}
        (App (App (Val (if recCall then (@! os.MkdirAll) else (@! os.Mkdir))) (Val #(child d b))) (Val #(W32 448)))
      {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
          ∃ o, ⌜o.isSome⌝ ∗ Q o ∗ mkOutN j (.only [b]) b h (DFrac.own q) o }} := by
    cases recCall
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iintro %Φ H HΦ
      wp_apply os.Mkdir.wp_proofSncW d b (W32 448) R j (.only [b]) (DFrac.own qd) h q q Q
        hb (by simp [NameSet.Mem]) hn (Qp.half_add_half 1) (by decide) $$ H
        as %err ⟨-, Hp, Hperm, %hw, %o, %ho, HQ, Hout⟩
      have he : err = interface.nil := hw ⟨hne.on, hf⟩
      subst he
      iapply HΦ
      iframe Hp Hperm
      iexists o; iframe HQ Hout
      ipureintro; exact ho rfl
    · simp only [↓reduceIte]
      exact os.MkdirAll.wp_proofSNE os.Mkdir.wp_proofSncW d b (W32 448) R j qd h q q Q hb hn (Qp.half_add_half 1)
        (by decide) hne hf
  iintro %Φ ⟨#Hos, #Hi, #Hs, Hp, Hperm, Hn⟩ HΦ
  icases (osNames_join j _ q q h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hn, Hr⟩
  ihave Hau := (osAUnc_of _ Q Q True osAuMask (fun _ _ => .rfl)) $$ %trivial Hr
  wp_apply hcall $$ [$Hos $Hi $Hs $Hp $Hperm $Hn $Hau] as ⟨Hp, Hperm, %o, %ho, HQ, Ho⟩
  obtain ⟨⟨x, s, J⟩, rfl⟩ := Option.isSome_iff_exists.1 ho
  dsimp only [Q, mkOutN, mkNew]
  icases HQ with ⟨⟨-, Hn⟩, %hJ, HJ, %hJc⟩
  icases Ho with ⟨-, Hr⟩
  ihave Hn := (osNames_join j _ q q _ (Qp.half_add_half 1)).1 $$ [Hn Hr]
  · iframe
  iapply HΦ
  iframe Hp Hperm
  iexists J, _, hJ
  iframe Hn HJ
  ipureintro
  refine ⟨?_, hJc.1⟩
  simp only [NamesH.log]
  rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem])]
  simp

set_option linter.deprecated false in
private theorem wp_mkTwo (d b c : GoString) (R : Roots) (j : Ino) (qd : Qp)
    (h : NamesH) (hb : NameOk b) (hc : NameOk c) (hn : h.cur !! b = none)
    (hne : FsNoErr) (hf : PathFits (child (child d b) c)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
        osCallPerm (callKey R d) 1 ∗ osNames j (.only [b]) (DFrac.own 1) h }}
      (App (App (Val (@! os.MkdirAll)) (Val #(child (child d b) c))) (Val #(W32 448)))
    {{ RET #interface.nil; osCallPerm (callKey R d) 1 ∗
        ∃ (J K : Ino) (a e : Qp) (hp hJ hx hK : NamesH),
          osPathS R d (.own a) j ∗ osPathS R (child d b) (.own e) J ∗
          osNames J (.only [c]) (.own 1) hJ ∗ osNames J (.except [c]) (.own 1) hx ∗
          osNames K (.except []) (.own 1) hK ∗ osLogLb hp.next ∗
          ⌜hJ.cur !! c = some (.dir K) ∧ hx.cur = ∅ ∧ hK.cur = ∅⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hn⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  try wp_auto
  try rw [show (go!"os.Stat" : GoString) = os.Stat from rfl]
  wp_apply wp_statBelow d b c R j (.only [b]) _ (DFrac.own 1) h 1 hb hc (by simp [NameSet.Mem]) hn
    $$ [Hp Hn Hperm] as %fi %err ⟨Hp, Hn, Hperm, %herr⟩
  · iframe; iframe #
  cases err with
  | nil => exact absurd rfl herr
  | ok ie =>
  try wp_auto
  have hplen : 0 < (child d b).length := by simp [child]; omega
  have hPne : (child (child d b) c) ≠ [] := by simp [child]
  have hpl := os.parentModel_length _ hPne
  rw [os.parentModel_child _ c hc] at hpl
  mkdirall_parent (child (child d b) c) (
    rw [os.parentModel_child _ c hc]
    try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    try wp_auto
    wp_apply filepathlite.VolumeName.wp_proofLex
    try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    try wp_auto
    have hpb : (child d b).length < 2 ^ 63 := by omega
    rw [decide_eq_true (show sint.Z (W64 (([] : GoString).length : Int)) <
        sint.Z (W64 ((child d b).length : Int)) by simp only [List.length_nil]; word)]
    try wp_auto
    have hall := wp_mkOne (GF := GF) true d b R j qd h hb hn hne (pathFits_of_child hf)
    simp only [↓reduceIte] at hall
    wp_apply hall $$ [Hp Hperm Hn] as ⟨Hp, Hperm, %J, %hp, %hJ, Hname, HJ, %hd⟩
    · iframe; iframe #
    imod osNames_next R j _ _ hp CoPset.subseteq_top $$ Hsi Hname with ⟨Hname, #HLp⟩
    imod osNames_splitAt R J c hJ CoPset.subseteq_top $$ Hsi HJ with ⟨Hc, Hx⟩
    obtain ⟨e, a, q, rfl, hq⟩ := os.qp_common qd 1
    icases osCallPerm_child R d b _ j 1 $$ Hp Hperm with ⟨Hp, Hperm⟩
    icases (osPathS_frac R d e a j).1 $$ Hp with ⟨Hpe, Hpa⟩
    icases (osNames_join j (.only [b]) e q hp hq).2 $$ Hname with ⟨Hne, -⟩
    ihave Hp := osPathS_child R d b (DFrac.own e) j J hp hb hd.1 $$ Hpe Hne
    try wp_auto
    try rw [show (go!"os.Mkdir" : GoString) = os.Mkdir from rfl]
    have hlast := wp_mkOne (GF := GF) false (child d b) c R J e (hJ.restrict J (.only [c]))
      hc (by simp only [NamesH.restrict, hd.2]; rfl) hne hf
    simp only [Bool.false_eq_true, ↓reduceIte] at hlast
    wp_apply hlast $$ [Hp Hperm Hc] as ⟨Hp, Hperm, %K, %hm, %hK, Hm, HK, %hmk⟩
    · iframe; iframe #
    try wp_auto
    icases osCallPerm_unchild R d b _ j 1 $$ Hpa Hperm with ⟨Hpa, Hperm⟩
    iapply HΦ
    iframe Hperm
    iexists J, K, a, e, hp, hm, hJ.restrict J (.except [c]), hK
    iframe Hpa Hp Hm Hx HK HLp
    ipureintro
    exact ⟨hmk.1, by simp only [NamesH.restrict, hd.2]; rfl, hmk.2⟩)

variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

omit [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] go_gctx [go.BasicIntoValInj] in
private theorem child_ne_parent (d b : GoString) : child d b ≠ d := by
  intro h
  have hlen := congrArg List.length h
  simp [child] at hlen

private theorem wp_touchTwo
    (wp_Exist : go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG))
    (wp_Clean : filepath.Clean.spec (GF := GF) (hG := hG))
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_IsDirWriteable : go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specNE (GF := GF) (hG := hG))
    (hSync : go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specNE (GF := GF) (hG := hG))
    (lg : Loc) (R : Roots) (j : Ino) (d b c : GoString) (q : Qp) (h : NamesH)
    (hb : NameOk b) (hc : NameOk c) (hlen : (child (child d b) c).length < 2 ^ 60)
    (hn : h.cur !! b = none) (hne : FsNoErr) (ht : PathFits (child (child (child d b) c) go!".touch")) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osPathS R d (DFrac.own q) j ∗
        osCallPerm (callKey R d) 1 ∗ osNames j (.only [b]) (DFrac.own 1) h }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #(child (child d b) c)))
    {{ RET #interface.nil; ∃ (J K : Ino) (a e r : Qp) (hJ hx hK : NamesH),
          osPathS R (child d b) (.own a) J ∗ osPathS R (child (child d b) c) (.own e) K ∗
          osCallPerm (callKey R (child (child d b) c)) 1 ∗
          osNames J (.only [c]) (.own r) hJ ∗ osNames J (.except [c]) (.own 1) hx ∗
          osNames K (.except []) (.own 1) hK ∗ osCommitLb hJ.next ∗
          ⌜e + r = 1 ∧ hJ.cur !! c = some (.dir K) ∧ hx.cur = ∅ ∧ hK.cur = ∅⌝ }} := by
  have hs := pathFits_of_child ht
  have hm := pathFits_of_child hs
  have hd := pathFits_of_child hm
  wp_start as ⟨#Hlg, #Hinv, #Hsi, Hp, Hperm, Hn⟩
  wp_auto
  ihave %hlgnn := zapLoggerOk_ne_null lg $$ Hlg
  simp only [hlgnn, decide_false, Bool.not_false]
  wp_apply Assert.wp_proofTrue as -
  icases osPathS_cleanAbs_keep R d _ j $$ Hp with ⟨Hp, %hclean⟩
  have hcm : filepath.CleanAbs (child d b) := by
    rw [show child d b = d ++ [path.slash] ++ b by simp [child]; rfl]
    exact filepath.cleanAbs_append d b hclean (cleanSeg_of_nameOk hb)
  have hex := wp_Exist (child (child d b) c) _ _
    (wp_statBelow d b c R j (.only [b]) (DFrac.own q) (.own 1) h 1 hb hc (by simp [NameSet.Mem]) hn)
  wp_apply hex $$ [Hp Hn Hperm] as %k ⟨%err, %hk, Hp, Hn, Hperm, %herr⟩
  · iframe; iframe #
  simp only [herr, decide_false] at hk
  subst hk
  wp_auto
  wp_apply wp_Clean (child (child d b) c)
  iintro %cl %hcl
  rw [abs_child hcm hc] at hcl
  subst hcl
  wp_auto
  wp_for_bind
  wp_for_step
  wp_apply hex $$ [Hp Hn Hperm] as %k ⟨%err, %hk, Hp, Hn, Hperm, %herr⟩
  · iframe; iframe #
  simp only [herr, decide_false] at hk
  subst hk
  simp only [Bool.not_false]
  rw [ite_eq_left (by simp)]
  wp_auto
  wp_apply wp_slice_literal (V := GoString) [child (child d b) c]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_append _ [child (child d b) c] slice.nil [] (DFrac.own 1)
    $$ [Hjsl Hcap] as %s1 ⟨Hs1, -, -⟩
  · iframe; iapply ownSlice_nil
  wp_apply wp_Dir (child (child d b) c)
  iintro %dr %hdr
  rw [dir_child_model hcm hc] at hdr
  subst dr
  wp_auto
  rw [decide_eq_false (Ne.symm (child_ne_parent _ _))]
  wp_auto
  wp_for_post
  wp_apply wp_Dir (child (child d b) c)
  iintro %dr %hdr
  rw [dir_child_model hcm hc] at hdr
  subst dr
  wp_auto
  inext
  wp_for_step
  wp_apply wp_Exist (child d b) _ _
    (os.Stat.wp_proofAbsentS d b R j (.only [b]) (DFrac.own q) (.own 1) h 1 hb
      (by simp [NameSet.Mem]) hn) $$ [Hp Hn Hperm] as %k ⟨%err, %hk, Hp, Hn, Hperm, %herr⟩
  · iframe; iframe #
  simp only [herr, decide_false] at hk
  subst hk
  simp only [Bool.not_false]
  rw [ite_eq_left (by simp)]
  wp_auto
  wp_apply wp_slice_literal (V := GoString) [child d b]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, Hcap⟩
  wp_auto
  wp_apply wp_slice_append _ [child d b] s1 [child (child d b) c] (DFrac.own 1)
    $$ [Hjsl Hcap Hs1] as %sl ⟨Hsl, -, -⟩
  · iframe
  wp_apply wp_Dir (child d b)
  iintro %dr %hdr
  rw [dir_child_model hclean hb] at hdr
  subst dr
  wp_auto
  rw [decide_eq_false (Ne.symm (child_ne_parent _ _))]
  wp_auto
  wp_for_post
  wp_apply wp_Dir (child d b)
  iintro %dr %hdr
  rw [dir_child_model hclean hb] at hdr
  subst dr
  wp_auto
  inext
  wp_for_step
  have hEx := wp_Exist d
    iprop(osInv ∗ osSharedInv R ∗ osPathS R d (DFrac.own q) j ∗ osCallPerm (callKey R d) 1)
    (fun err => iprop(osPathS R d (DFrac.own q) j ∗ osCallPerm (callKey R d) 1 ∗ ⌜err = interface.nil⌝))
    (by
      iintro %Φ' Hpre HΦ'
      wp_apply os.Stat.wp_proofDirSW _ R j (DFrac.own q) 1 $$ Hpre as %fi %err ⟨Hp, Hperm, Hor⟩
      iapply HΦ'
      iframe Hp Hperm
      icases Hor with (⟨%fs, %sz, %h1, -⟩ | %h2)
      · ipureintro; exact h1.1
      · exact absurd ⟨hne.on, hd⟩ h2.2)
  wp_apply hEx $$ [Hp Hperm] as %k ⟨%err, %hk, Hp, Hperm, %herr⟩
  · iframe; iframe #
  simp only [herr, decide_true] at hk
  subst hk
  simp only [Bool.not_true]
  rw [ite_eq_right (by simp only [decide_eq_true_eq]; intro h; exact Bool.false_ne_true (go.intoVal_inj h)),
    ite_eq_left (by simp)]
  try wp_auto
  wp_apply wp_mkTwo d b c R j q h hb hc hn hne hs $$ [Hp Hperm Hn]
    as ⟨Hperm, %J, %K, %qa, %qe, %hp, %hJ, %hx, %hK, Hp, Hm, Hc, Hx, HK, #HLp, %Hnew⟩
  · iframe; iframe #
  imod osNames_next R J _ _ hJ CoPset.subseteq_top $$ Hsi Hc with ⟨Hc, #HLm⟩
  ihave %hlenSl := ownSlice_len _ _ _ $$ Hsl
  have hl : sint.Z sl.len = 2 := by simp at hlenSl; word
  try wp_auto
  wp_for_bind
  wp_for_step
  have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by word
  rw [decide_eq_true hb0.2]
  simp only [↓reduceIte]
  try wp_auto
  try simp only [hb0, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [child d b, child (child d b) c]
    (.own 1) (child d b) hb0.1 $$ [Hsl] as Hsl
  · iframe; ipureintro; rfl
  wp_apply wp_Dir (child d b)
  iintro %dr %hdr
  rw [dir_child_model hclean hb] at hdr
  subst dr
  wp_apply hSync d R j (.own qa) 1 hp.next hne hd $$ [Hp Hperm] as ⟨Hp, Hperm, #Hcm⟩
  · iframe; iframe #
  try wp_auto
  wp_for_post
  inext
  wp_for_step
  have hb1 : 0 ≤ sint.Z (W64 0 + W64 1) ∧ sint.Z (W64 0 + W64 1) < sint.Z sl.len := by word
  rw [decide_eq_true hb1.2]
  simp only [↓reduceIte]
  try wp_auto
  try simp only [hb1, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0 + W64 1)) [child d b, child (child d b) c]
    (.own 1) (child (child d b) c) hb1.1 $$ [Hsl] as -
  · iframe; ipureintro; rfl
  wp_apply wp_Dir (child (child d b) c)
  iintro %dr %hdr
  rw [dir_child_model hcm hc] at hdr
  subst dr
  icases osCallPerm_child R d b _ j 1 $$ Hp Hperm with ⟨-, Hperm⟩
  wp_apply hSync _ R J (.own qe) 1 hJ.next hne hm $$ [Hm Hperm] as ⟨Hm, Hperm, #Hcj⟩
  · iframe; iframe #
  try wp_auto
  wp_for_post
  inext
  wp_for_step
  rw [decide_eq_false (show ¬ sint.Z (W64 0 + W64 1 + W64 1) < sint.Z sl.len by word)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  try wp_auto
  obtain ⟨e, a, r, rfl, hq⟩ := os.qp_common qe 1
  icases osCallPerm_child R _ c _ J 1 $$ Hm Hperm with ⟨Hm, Hperm⟩
  icases (osPathS_frac R _ e a J).1 $$ Hm with ⟨Hpe, Hpa⟩
  icases (osNames_join J (.only [c]) e r hJ hq).2 $$ Hc with ⟨Hne, Hnr⟩
  ihave Hpc := osPathS_child R _ c (.own e) J K hJ hc Hnew.1 $$ Hpe Hne
  icases (osNames_join K _ _ _ hK (Qp.half_add_half 1)).2 $$ HK with ⟨HK, HL⟩
  ihave #HLm2 := osNamesLend_own (GF := GF) K (.except []) (1 : Qp).half (touchOk K)
  wp_apply wp_IsDirWriteable _ R K (.own e) (.except []) (1 : Qp).half (1 : Qp).half 1 hK
    (fun h' => osNames K (.except []) (.own (1 : Qp).half) h') hlen (by simp [NameSet.Mem])
    (Qp.half_add_half 1) (by rw [Hnew.2.2]; simp) hne ht
    $$ [Hpc Hperm HK HL] as ⟨Hpc, Hperm, %hT, HK, HL, %hpost⟩
  · iframe; iframe #
  ihave HK := (osNames_join K _ _ _ hT (Qp.half_add_half 1)).1 $$ [HK HL]
  · iframe
  iapply HΦ
  iexists J, K, a, e, r, hJ, hx, hT
  iframe Hpa Hpc Hperm Hnr Hx HK Hcj
  ipureintro
  refine ⟨hq, Hnew.1, Hnew.2.1, ?_⟩
  apply GMap.ext; intro x
  by_cases he : x = go!".touch"
  · subst he; rw [hpost.1]; simp
  · rw [hpost.2 x he, Hnew.2.2]

namespace restore
open backend.SnapshotPipe

/-- Both WAL publication names are absent in the new member directory. -/
def freshWal (jp : Ino) : IProp GF :=
  iprop(∃ hw ht : NamesH, osNames jp (.only [go!"wal"]) (.own 1) hw ∗
    osNames jp (.only [tmpName go!"wal"]) (.own 1) ht ∗
    ⌜hw.cur !! go!"wal" = none ∧ ht.cur !! tmpName go!"wal" = none⌝)

omit [go.BasicIntoValInj] [os.Assumptions] [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] sem in
private theorem prepareFresh (R : Roots) (root : GoString) (J K : Ino) (a e r : Qp)
    (hJ hx hK : NamesH) (he : e + r = 1) (hk : hJ.cur !! go!"snap" = some (.dir K))
    (hx0 : hx.cur = ∅) (hk0 : hK.cur = ∅) :
    osSharedInv (GF := GF) R ∗
    osPathS R (child root go!"member") (.own a) J ∗
    osPathS R (child (child root go!"member") go!"snap") (.own e) K ∗
    osCallPerm (callKey R (child (child root go!"member") go!"snap")) 1 ∗
    osNames J (.only [go!"snap"]) (.own r) hJ ∗ osNames J (.except [go!"snap"]) (.own 1) hx ∗
    osNames K (.except []) (.own 1) hK ∗ osCommitLb hJ.next ⊢ |={⊤}=>
      restoreDirReady R J (child root go!"member") go!"snap" (e + a) ∗ freshWal J := by
  iintro ⟨#Hsi, Hpa, Hpc, Hperm, Hnr, Hx, HK, Hcj⟩
  imod osNames_splitAt R K go!"db" hK CoPset.subseteq_top $$ Hsi HK with ⟨Hdb, Hrest⟩
  imod osNames_split R J (.except [go!"snap"]) [go!"wal"] hx CoPset.subseteq_top $$ Hsi Hx
    with ⟨Hw, Hx⟩
  imod osNames_split R J _ [tmpName go!"wal"] _ CoPset.subseteq_top $$ Hsi Hx with ⟨Ht, -⟩
  imodintro
  isplitr [Hw Ht]
  · iunfold restoreDirReady
    iexists K, hJ, hK.restrict K (.only [go!"db"]), hK.restrict K (.except [go!"db"]), e, a, r, hJ.next
    iframe Hcj Hpa Hnr Hrest Hpc Hperm Hdb
    ipureintro
    refine ⟨rfl, he, hk, Nat.le_refl _, ?_, ?_⟩
    · simp only [NamesH.restrict, hk0]; rfl
    · simp only [NamesH.restrict, hk0]; rfl
  rw [show (NameSet.except [go!"snap"]).inter [go!"wal"] = .only [go!"wal"] by decide,
      show ((NameSet.except [go!"snap"]).diff [go!"wal"]).inter [tmpName go!"wal"] =
          .only [tmpName go!"wal"] by decide]
  iunfold freshWal
  iexists hx.restrict J (.only [go!"wal"]),
    (hx.restrict J ((NameSet.except [go!"snap"]).diff [go!"wal"])).restrict J (.only [tmpName go!"wal"])
  iframe Hw Ht
  ipureintro
  simp only [NamesH.restrict, hx0]
  exact ⟨rfl, rfl⟩

variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
set_option synthInstance.maxSize 4096

/-- Create member/snap under an existing data directory with no member
entry. The caller keeps the parent directory, the absent WAL names and
the full call permission in restoreDirReady. -/
theorem wp_createFreshDirectory (lg : Loc) (R : Roots) (jr : Ino) (root : GoString) (qr : Qp)
    (h : NamesH) (hlen : (child (child root go!"member") go!"snap").length < 2 ^ 60)
    (hfresh : h.cur !! go!"member" = none) (hne : FsNoErr)
    (ht : PathFits (child (child (child root go!"member") go!"snap") go!".touch")) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ osPathS R root (.own qr) jr ∗
        osCallPerm (callKey R root) 1 ∗ osNames jr (.only [go!"member"]) (.own 1) h }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAll)) (Val #lg))
        (Val #(child (child root go!"member") go!"snap")))
    {{ RET #interface.nil; ∃ (jp : Ino) (qp : Qp),
        restoreDirReady R jp (child root go!"member") go!"snap" qp ∗ freshWal jp }} := by
  wp_start as ⟨#Hlg, #Hinv, #Hsi, #Hab, Hp, Hperm, Hn⟩
  wp_auto
  wp_apply wp_touchTwo walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Exist
      walfs.filepath.wp_Clean walfs.filepath.wp_Dir
      walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteableNE
      walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_syncDirNE
      lg R jr root go!"member" go!"snap" qr h (by decide) (by decide) hlen hfresh hne ht
    $$ [Hp Hperm Hn] as ⟨%J, %K, %a, %e, %r, %hJ, %hx, %hK, Hpa, Hpc, Hperm, Hnr, Hx, HK, Hcj, %hf⟩
  · iframe; iframe #
  try wp_auto
  iapply wp_fupd
  wp_apply walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_ReadDir (child (child root go!"member") go!"snap")
      slice.nil [] [] (DFrac.own 1) R K (DFrac.own e) 1 (.except []) (DFrac.own 1) hK rfl
      $$ [Hpc Hperm HK]
  · iframe
    isplitl []; iassumption
    isplitl []; iassumption
    isplitl []; iassumption
    isplitl []
    · iapply ownSlice_nil
    iapply BigSepL.bigSepL_nil.2
    iempintro
  iintro %res %err ⟨Hpc, Hperm, HK, -, Hres⟩
  icases Hres with (⟨%names, %rs, %hrd, Hr⟩ | ⟨%herr, -⟩)
  · obtain ⟨rfl, -, hnm, -, hout⟩ := hrd
    have hnames : names = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro b hb
      have := (hnm b (by simp [NameSet.Mem])).2 hb
      rw [hf.2.2.2] at this; simp at this
    subst hnames
    obtain ⟨srt, hperm, -, hrs⟩ := hout
    have hsrt : srt = [] := (List.Perm.nil_eq hperm).symm
    subst hsrt
    simp only [fileutil.optsExt, List.foldl_nil, ↓reduceIte] at hrs
    subst hrs
    ihave %hl := ownSlice_len _ _ _ $$ Hr
    have hr0 : res.len = W64 0 := by simp at hl; word
    imod prepareFresh R root J K a e r hJ hx hK hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
      $$ [$Hsi $Hpa $Hpc $Hperm $Hnr $Hx $HK $Hcj] with Hout
    wp_auto
    rw [hr0]
    wp_auto
    imodintro
    iapply HΦ
    iexists J, e + a
    iexact Hout
  · exact absurd ⟨hne.on, pathFits_of_child ht, hne.on⟩ herr.2

end restore
end EtcdGrove
end Perennial
