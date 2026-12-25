/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdmain/identifyDataDirOrDie.lean`: `fileutil.ReadDir`, whose error is `ENOENT` only when the directory is
absent, and a loop over the names. `os.IsNotExist` is translated by name only: its spec is a hypothesis with no proof yet.
(p2-su-main, 2026-12-24) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.identifyDataDirOrDie
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDirAbsentErr
public import Spec.os.IsNotExist
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- **`ReadDir(dir)` of a data directory**: the names, sorted, of which `member` and `proxy` are there as `D` says, or an error whose errno is
`ENOENT` only if the directory is absent. -/
theorem etcdmain.DataDir.wp_ReadDir
    (wp_ReadDir : fileutil.ReadDir.specErrno (GF := GF) (hG := hG))
    (wp_ReadDirAbsent : fileutil.ReadDir.specAbsentErr (GF := GF) (hG := hG))
    (dir : GoString) (R : Roots) (qc : Qp) (D : etcdmain.DataDir) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗ osSharedInv R ∗ D.own R dir qc }}
      (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.fileutil.ReadDir)) (Val #dir)) (Val #slice.nil))
    {{ (r : GoSlice) (err : GoInterface), RET (PairV #r #err); D.own R dir qc ∗
        ((∃ rs : List GoString, ⌜err = interface.nil ∧ (go!"member" ∈ rs ↔ D.hasMember) ∧ (go!"proxy" ∈ rs ↔ D.hasProxy)⌝ ∗ r ↦* rs) ∨
         (∃ e : w64, ⌜e ≠ 0 ∧ (e = ENOENT → D.hasMember = false ∧ D.hasProxy = false)⌝ ∗ os.errnoPathErr err e)) }} := by
  iintro %Φ ⟨#Hpkg, #Hinv, #Hsi, HD⟩ HΦ
  ihave Hsl : slice.nil ↦*{DFrac.own 1} ([] : List GoFunc) $$ []
  · iapply ownSlice_nil
  cases D with
  | absent d b j dq c =>
    simp only [etcdmain.DataDir.own]
    icases HD with ⟨%hd, Hp, Hperm, Hn⟩
    obtain ⟨rfl, hb, hN, hh⟩ := hd
    wp_apply (wp_ReadDirAbsent d b slice.nil [] [] (DFrac.own 1) R j dq qc c.names c.dq c.h rfl hb hN hh) $$ [Hp Hperm Hn Hsl]
      as %r %err ⟨Hp, Hperm, Hn, -, -, %e, %he, #Herr⟩
    · iframe; iframe #
      try iapply BigSepL.bigSepL_nil.2
      try iempintro
    iapply HΦ
    iframe Hp Hperm Hn
    isplitr
    · ipureintro; exact ⟨rfl, hb, hN, hh⟩
    iright; iexists e; iframe Herr; ipureintro
    exact ⟨he.1, fun _ => ⟨rfl, rfl⟩⟩
  | there j dq m p =>
    simp only [etcdmain.DataDir.own]
    icases HD with ⟨%hd, Hp, Hperm, Hm, Hpr⟩
    wp_apply (wp_ReadDir dir slice.nil [] [] (DFrac.own 1) R j dq qc _ iprop(osNames j m.names m.dq m.h ∗ osNames j p.names p.dq p.h) _ _
      (os.namesKnown_pair j m.names p.names m.dq p.dq m.h p.h go!"member" go!"proxy" hd.1 hd.2) rfl) $$ [Hp Hperm Hm Hpr Hsl]
      as %r %err ⟨Hp, Hperm, ⟨Hm, Hpr⟩, -, Hr⟩
    · iframe; iframe #
      try iapply BigSepL.bigSepL_nil.2
      try iempintro
    iapply HΦ
    iframe Hp Hperm Hm Hpr
    isplitr
    · ipureintro; exact hd
    icases Hr with (⟨%names, %rs, %hr, Hr⟩ | ⟨%e, %he, #Herr⟩)
    · obtain ⟨herr, -, hmem, -, srt, hperm, -, hrs⟩ := hr
      rw [show fileutil.optsExt ([] : List GoString) = "" from rfl, ite_eq_left rfl] at hrs
      subst hrs
      ileft; iexists rs; iframe Hr; ipureintro
      have h1 := hmem go!"member" (by simp [NameSet.Mem])
      have h2 := hmem go!"proxy" (by simp [NameSet.Mem])
      rw [ite_eq_left rfl] at h1
      rw [ite_eq_right (by decide)] at h2
      exact ⟨herr, hperm.symm.mem_iff.trans h1.symm, hperm.symm.mem_iff.trans h2.symm⟩
    · iright; iexists e; iframe Herr; ipureintro
      exact ⟨he.1, fun h => absurd h he.2.1⟩

theorem etcdmain.identifyDataDirOrDie.wp_proof
    (wp_ReadDir : fileutil.ReadDir.specErrno (GF := GF) (hG := hG))
    (wp_ReadDirAbsent : fileutil.ReadDir.specAbsentErr (GF := GF) (hG := hG))
    (wp_IsNotExist : os.IsNotExist.spec (GF := GF) (hG := hG))
    (wp_Fatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Error : zap.Error.spec (GF := GF) (hG := hG)) :
    etcdmain.identifyDataDirOrDie.spec (GF := GF) (hG := hG) := by
  intro lg dir R qc D
  wp_start as ⟨#Hv, #Hlg, #Hinv, #Hsi, HD⟩
  ihave #Hos : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hfu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  iunfold etcdmain.dirTypesInit at Hv
  icases Hv with ⟨#Hvm, #Hvp, #Hve⟩
  try wp_auto
  wp_apply (etcdmain.DataDir.wp_ReadDir wp_ReadDir wp_ReadDirAbsent dir R qc D) $$ [HD] as %r %err ⟨HD, Hr⟩
  · iframe HD; iframe #
  try wp_auto
  icases Hr with (⟨%rs, %hr, Hr⟩ | ⟨%e, %he, #Herr⟩)
  · obtain ⟨rfl, hm, hp⟩ := hr
    try wp_auto
    ihave %Hrl := ownSlice_len _ _ _ $$ Hr
    ihave IH : iprop(∃ (k : Nat) (x : GoString), "i" ∷ i_ptr ↦ W64 k ∗ "name" ∷ name_ptr ↦ x ∗ "%Hk" ∷ ⌜k ≤ rs.length⌝ ∗
        "m" ∷ m_ptr ↦ decide (go!"member" ∈ rs.take k) ∗ "p" ∷ p_ptr ↦ decide (go!"proxy" ∈ rs.take k) ∗ "Hr" ∷ r ↦* rs) $$ [i name m p Hr]
    · iexists 0, _
      simp only [named, List.take_zero, List.not_mem_nil, decide_false]
      iframe
      ipureintro; omega
    wp_for IH
    by_cases hk : k < rs.length
    · have hc : sint.Z (W64 (k : Int)) < sint.Z r.len := by word
      simp only [decide_eq_true hc, ↓reduceIte]
      try wp_auto
      have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
      simp only [h0, hc, and_self, ↓reduceIte]
      obtain ⟨y, hy⟩ : ∃ y, rs[k]? = some y := ⟨_, List.getElem?_eq_getElem hk⟩
      wp_apply wp_load_slice_index r (sint.Z (W64 (k : Int))) rs (DFrac.own 1) y h0 $$ [Hr] as Hr
      · iframe; ipureintro; rw [show (sint.Z (W64 (k : Int))).toNat = k by word]; exact hy
      have htk : rs.take (k + 1) = rs.take k ++ [y] := by rw [List.take_add_one, hy]; rfl
      have hw : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
      try wp_auto
      have hmk : decide (go!"member" ∈ rs.take (k + 1)) = (decide (go!"member" ∈ rs.take k) || decide (y = go!"member")) := by
        rw [htk]; simp [List.mem_append, eq_comm]
      have hpk : decide (go!"proxy" ∈ rs.take (k + 1)) = (decide (go!"proxy" ∈ rs.take k) || decide (y = go!"proxy")) := by
        rw [htk]; simp [List.mem_append, eq_comm]
      by_cases hym : y = go!"member"
      · rw [decide_eq_true hym]
        have hyp : ¬ y = go!"proxy" := by rw [hym]; decide
        try wp_auto
        wp_for_post
        rw [hw]
        iframe
        iexists k + 1, _
        rw [hmk, hpk, decide_eq_true hym, decide_eq_false hyp, Bool.or_true, Bool.or_false]
        simp only [named]
        iframe
        ipureintro; omega
      · rw [decide_eq_false hym]
        try wp_auto
        by_cases hyp : y = go!"proxy"
        · rw [decide_eq_true hyp]
          try wp_auto
          wp_for_post
          rw [hw]
          iframe
          iexists k + 1, _
          rw [hmk, hpk, decide_eq_false hym, decide_eq_true hyp, Bool.or_true, Bool.or_false]
          simp only [named]
          iframe
          ipureintro; omega
        · rw [decide_eq_false hyp]
          try wp_auto
          wp_apply wp_String _ _ $$ [] as %f1 -
          try wp_auto
          wp_apply wp_String _ _ $$ [] as %f2 -
          try wp_auto
          wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1, f2]
          isplitr
          · ipureintro; rfl
          iintro %sl -
          try wp_auto
          wp_apply wp_Warn lg _ _ $$ []
          · iframe #
          try wp_auto
          wp_for_post
          rw [hw]
          iframe
          iexists k + 1, _
          rw [hmk, hpk, decide_eq_false hym, decide_eq_false hyp, Bool.or_false, Bool.or_false]
          simp only [named]
          iframe
          ipureintro; omega
    · have hc : ¬ sint.Z (W64 (k : Int)) < sint.Z r.len := by word
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hkl : k = rs.length := by omega
      subst hkl
      rw [List.take_length, show decide (go!"member" ∈ rs) = D.hasMember by simp [hm], show decide (go!"proxy" ∈ rs) = D.hasProxy by simp [hp]]
      try wp_auto
      cases hM : D.hasMember <;> cases hP : D.hasProxy <;> try wp_auto
      · rw [show go!"empty" = D.type by simp [etcdmain.DataDir.type, hM, hP]]
        iapply HΦ; iframe HD; ipureintro; simp
      · rw [show go!"proxy" = D.type by simp [etcdmain.DataDir.type, hM, hP]]
        iapply HΦ; iframe HD; ipureintro; simp
      · rw [show go!"member" = D.type by simp [etcdmain.DataDir.type, hM]]
        iapply HΦ; iframe HD; ipureintro; simp
      · wp_apply wp_Fatal lg _ _ $$ [] as %v %hF
        · iframe #
        exact hF.elim
  · ihave %hne := os.errnoPathErr_ne err e $$ Herr
    cases err with
    | nil => exact absurd rfl hne
    | ok ie =>
    try wp_auto
    wp_apply wp_IsNotExist _ (decide (e = ENOENT)) $$ []
    · iright; iexists e; iframe Herr; ipureintro; exact ⟨he.1, rfl⟩
    wp_if_destruct
    · try wp_auto
      have hD := he.2 rfl
      rw [show go!"empty" = D.type by simp [etcdmain.DataDir.type, hD.1, hD.2]]
      iapply HΦ
      iframe HD
      ipureintro; simp [hD.1]
    · try wp_auto
      wp_apply wp_String _ _ $$ [] as %f1 -
      try wp_auto
      wp_apply wp_Error _ $$ [] as %f2 -
      try wp_auto
      wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1, f2]
      isplitr
      · ipureintro; rfl
      iintro %sl -
      try wp_auto
      wp_apply wp_Fatal lg _ _ $$ [] as %v %hF
      · iframe #
      exact hF.elim

end proof

end EtcdGrove
end Perennial
