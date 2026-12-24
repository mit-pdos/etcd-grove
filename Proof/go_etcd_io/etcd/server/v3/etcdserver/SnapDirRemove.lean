/-
**`os.Remove` of a name of the snapshot directory's pinned claim** (F1 option 2, phase B, 2026-12-04; for
`bootstrapSnapDirClean.spec`): `Proof/os/RemoveParts.lean`'s proof of `os.Remove`, with the claim held whole in the
snapshot directory's invariant, pinned by the caller (`snapPin`, `SnapDirSteps.lean`), instead of split between the
caller and an atomic update. Go (this repository's model, `TrustedCode/os.lean`): `ignoringEINTR` around
`syscall.Unlink(name)` (`CallBegin`, then the extension's `Unlink`); on an error, `ignoringEINTR` around
`syscall.Rmdir(name)`, then a `*PathError`. Each attempt is a `CallBegin` (at the log's bound of the pinned history,
`osLogLb h.next`) and a step with the invariant opened (`wp_pin_step`, a later credit from the attempt's pure
steps): an unlink of a file logs the removal, which keeps the no-directory fact (`noDirAt_log_remove`) and the
name-length fact (`shortAt_log_remove`); an unlink of a
name holding nothing fails (`wp_osUnlinkSN_none`); every rmdir fails, the name holding no directory
(`wp_osRmdirSN_none`). The error is unconstrained. Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirSteps
public import Spec.os.RemoveN
public import Proof.os.ErrorOk
public import Proof.os.SharedExt
public import Proof.os.UnlinkN
public import Proof.os.IgnoringEINTR
public import Proof.errors.ErrReadable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapSteps

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

/-- **What a removal of `b` leaves of the pinned history `h`**: `b` holds no directory, holds what it held or
nothing, and every other name of the claim is unchanged. -/
def rmOk (h : NamesH) (b : GoString) (hc : NamesH) : Prop :=
  (∀ J', hc.cur !! b ≠ some (.dir J')) ∧ (hc.cur !! b = h.cur !! b ∨ hc.cur !! b = none) ∧
  ∀ b', Nsd.Mem b' → b' ≠ b → hc.cur !! b' = h.cur !! b'

theorem rmOk_refl (h : NamesH) (b : GoString) (hnd : ∀ J', h.cur !! b ≠ some (.dir J')) : rmOk h b h :=
  ⟨hnd, .inl rfl, fun _ _ _ => rfl⟩

theorem rmOk_log (h : NamesH) (b : GoString) (hc : NamesH) (x : Nat) (e : LogEntry) (hbN : Nsd.Mem b)
    (hok : rmOk h b hc) : rmOk h b (hc.log x e (restrictN Nsd (GMap.delete b hc.cur))) := by
  have hb : (hc.log x e (restrictN Nsd (GMap.delete b hc.cur))).cur !! b = none := by
    simp only [NamesH.log]; rw [restrictN_lookup _ _ _ hbN]; exact GMap.lookup_delete _ _
  unfold rmOk
  refine ⟨fun J' h' => ?_, Or.inr hb, fun b' hb' hne => ?_⟩
  · rw [hb] at h'; cases h'
  simp only [NamesH.log]
  rw [restrictN_lookup _ _ _ hb', GMap.lookup_delete_ne _ (Ne.symm hne)]
  exact hok.2.2 b' hb' hne

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [backend.FsNoErrAll]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
-- (row 6b-2) the caller's publication capability, carried by the prefix's handle
variable {C : IProp GF}
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
theorem os.Remove.wp_proofSnapPin (sd b : GoString) (N : Namespace) (P : Ino → NamesH → IProp GF)
    (hP : PinOpenLaw N sd P) (J : Ino) (h : NamesH) (R : Roots) (dq : DFrac) (qc : Qp)
    (hb : NameOk b) (hbN : Nsd.Mem b) (hnd : ∀ J', h.cur !! b ≠ some (.dir J')) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R sd dq J ∗
        osCallPerm (callKey R sd) qc ∗ P J h ∗ osLogLb h.next }}
      (App (Val (@! os.Remove)) (Val #(child sd b)))
    {{ (err : GoInterface), RET #err; errReadableOrNil err ∗ osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗
        ∃ hc, P J hc ∗ osLogLb hc.next ∗ ⌜rmOk h b hc⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hpin, #Hlb⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  try wp_auto
  rw [recv_eq_func_mk]
  -- the unlink loop
  wp_apply (os.ignoringEINTR.wp_proof _
    iprop(name_ptr ↦ child sd b ∗ osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗
      ∃ hc, P J hc ∗ osLogLb hc.next ∗ ⌜rmOk h b hc⌝)
    (fun _ => iprop(name_ptr ↦ child sd b ∗ osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗
      ∃ hc, P J hc ∗ osLogLb hc.next ∗ ⌜rmOk h b hc⌝)))
    $$ [name Hp Hperm Hpin] as %e ⟨Hname, Hp, Hperm, %hc, Hpin, #Hlbc, %hok⟩
  · isplitl [name Hp Hperm Hpin]
    · isplitl [name]
      · iexact name
      isplitl [Hp]
      · iexact Hp
      isplitl [Hperm]
      · iexact Hperm
      iexists h
      isplitl [Hpin]
      · iexact Hpin
      isplitl []
      · iexact Hlb
      ipureintro; exact rmOk_refl h b hnd
    iintro !>
    unfold os.eintrCall
    iintro %Φ' ⟨Hname, Hp, Hperm, %hc, Hpin, #Hlbc, %hok⟩ HΦ'
    rw [← recv_eq_func_mk]
    wp_call
    wp_auto_lc 1
    irename : (_ ↦ (_ : GoInterface) : IProp GF) => Hres0c
    wp_func_call; wp_call
    try wp_auto
    irename «$res0» => Hres0u
    icases osCallPerm_child R sd b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    wp_stub syscall.fsUnlink.impl
    wp_apply +noauto wp_osCallBeginS R _ qc hc.next CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hperm Hlbc as %t %s0 %hs Hk Hls
    iclear Hls
    wp_apply +noauto (wp_pin_step "Unlink" _ sd N P hP J hc) $$ Hlc1 Hpin
      [Hp Hk HΦ' Hname Hres0c Hres0u]
    iintro %n Hn %hnd0
    rcases hcf : hc.cur !! b with _ | nd
    · -- nothing at `b`: the unlink fails
      iapply wp_osUnlinkSN_none R sd b J Nsd dq (DFrac.own 1) hc t s0 qc hb hbN
        (fun i hi => by rw [hcf] at hi; cases hi) hP.1 hP.2.1 $$ Hos Hsi Hp Hn Hk
      iintro %e %he Hperm Hp Hn
      iexists hc
      iframe Hn
      isplitr
      · ipureintro; exact hnd0
      iintro Hpin #Hlb'
      try wp_auto
      wp_apply errnoErr.wp_proof
      try wp_auto
      iapply HΦ'
      try dsimp only
      by_cases he4 : e = W64 4
      · ileft
        isplitr
        · ipureintro; exact he4
        iframe
        (first | (iexists hc; isplitl [Hpin]; iexact Hpin; isplitl []; iexact Hlb'; ipureintro; exact hok) | (isplitl []; iexact Hlb'; ipureintro; exact hok))
      · iright
        isplitr
        · ipureintro; exact he4
        iframe
        (first | (iexists hc; isplitl [Hpin]; iexact Hpin; isplitl []; iexact Hlb'; ipureintro; exact hok) | (isplitl []; iexact Hlb'; ipureintro; exact hok))
    rcases nd with i | J'
    rotate_left
    · exact absurd hcf (hok.1 J')
    -- a file at `b`: the unlink logs its removal, or fails with no effect
    iapply wp_osUnlinkSN R sd b J i Nsd dq hc t s0 qc hb hbN hcf hs hP.1 hP.2.1
      $$ Hos Hsi Hp Hn Hk
    iintro %e Hperm Hp Hres
    unfold osNamesAfter
    icases Hres with (⟨%he, Hn⟩ | ⟨%x, -, Hn⟩)
    · iexists hc
      iframe Hn
      isplitr
      · ipureintro; exact hnd0
      iintro Hpin #Hlb'
      try wp_auto
      wp_apply errnoErr.wp_proof
      try wp_auto
      iapply HΦ'
      try dsimp only
      by_cases he4 : e = W64 4
      · ileft
        isplitr
        · ipureintro; exact he4
        iframe
        (first | (iexists hc; isplitl [Hpin]; iexact Hpin; isplitl []; iexact Hlb'; ipureintro; exact hok) | (isplitl []; iexact Hlb'; ipureintro; exact hok))
      · iright
        isplitr
        · ipureintro; exact he4
        iframe
        (first | (iexists hc; isplitl [Hpin]; iexact Hpin; isplitl []; iexact Hlb'; ipureintro; exact hok) | (isplitl []; iexact Hlb'; ipureintro; exact hok))
    · iexists _
      iframe Hn
      isplitr
      · ipureintro
        refine ⟨noDirAt_log_remove hc J n x b (.file i) s0 _ hnd0.1 ?_,
          shortAt_log_remove hc J n x b (.file i) s0 _ hnd0.2 ?_⟩ <;>
        (rw [restrictN_lookup _ _ _ hbN]; exact GMap.lookup_delete _ _)
      iintro Hpin #Hlb'
      have hok' := rmOk_log h b hc x ⟨.remove J b (.file i), s0⟩ hbN hok
      try wp_auto
      wp_apply errnoErr.wp_proof
      try wp_auto
      iapply HΦ'
      try dsimp only
      by_cases he4 : e = W64 4
      · ileft
        isplitr
        · ipureintro; exact he4
        iframe
        (first | (iexists _; isplitl [Hpin]; iexact Hpin; isplitl []; iexact Hlb'; ipureintro; exact hok') | (isplitl []; iexact Hlb'; ipureintro; exact hok'))
      · iright
        isplitr
        · ipureintro; exact he4
        iframe
        (first | (iexists _; isplitl [Hpin]; iexact Hpin; isplitl []; iexact Hlb'; ipureintro; exact hok') | (isplitl []; iexact Hlb'; ipureintro; exact hok'))
  -- after the unlink loop
  by_cases h0 : e = 0
  · subst h0
    simp only [errnoErr, ↓reduceIte]
    try wp_auto
    iapply HΦ
    isplitr
    · iapply errReadableOrNil_nil
    iframe
    (first | (iexists hc; isplitl [Hpin]; iexact Hpin; isplitl []; iexact Hlbc; ipureintro; exact hok) | (isplitl []; iexact Hlbc; ipureintro; exact hok))
  simp only [errnoErr, h0, ↓reduceIte]
  try wp_auto
  rw [recv_eq_func_mk]
  -- the rmdir loop: every attempt fails, `b` holding no directory
  wp_apply (os.ignoringEINTR.wp_proof _
    iprop(name_ptr ↦ child sd b ∗ osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗
      P J hc ∗ osLogLb hc.next)
    (fun e1 => iprop(⌜e1 ≠ W64 0⌝ ∗ name_ptr ↦ child sd b ∗ osPathS R sd dq J ∗
      osCallPerm (callKey R sd) qc ∗ P J hc ∗ osLogLb hc.next)))
    $$ [Hname Hp Hperm Hpin] as %e1 ⟨%he1, Hname, Hp, Hperm, Hpin, -⟩
  · iframe
    isplitl []
    · iexact Hlbc
    iintro !>
    unfold os.eintrCall
    iintro %Φ' ⟨Hname, Hp, Hperm, Hpin, #Hlbc'⟩ HΦ'
    rw [← recv_eq_func_mk]
    wp_call
    wp_auto_lc 1
    irename : (_ ↦ (_ : GoInterface) : IProp GF) => Hres0c
    wp_func_call; wp_call
    try wp_auto
    irename «$res0» => Hres0u
    icases osCallPerm_child R sd b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    wp_stub syscall.fsRmdir.impl
    wp_apply +noauto wp_osCallBeginS R _ qc hc.next CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hperm Hlbc' as %t1 %s1 %hs1 Hk1 Hls1
    iclear Hls1
    wp_apply +noauto (wp_pin_step "Rmdir" _ sd N P hP J hc) $$ Hlc1 Hpin
      [Hp Hk1 HΦ' Hname Hres0c Hres0u]
    iintro %n Hn %hnd0
    iapply wp_osRmdirSN_none R sd b J Nsd dq (DFrac.own 1) hc t1 s1 qc hb hbN hok.1
      hP.1 hP.2.1 $$ Hos Hsi Hp Hn Hk1
    iintro %e1 %he1 Hperm Hp Hn
    iexists hc
    iframe Hn
    isplitr
    · ipureintro; exact hnd0
    iintro Hpin #Hlb'
    try wp_auto
    wp_apply errnoErr.wp_proof
    try wp_auto
    iapply HΦ'
    try dsimp only
    by_cases he4 : e1 = W64 4
    · ileft
      isplitr
      · ipureintro; exact he4
      iframe
      iexact Hlb'
    · iright
      isplitr
      · ipureintro; exact he4
      iframe
      isplitl []
      · ipureintro; exact he1
      iexact Hlb'
  have he1' : ¬ e1 = 0 := he1
  simp only [errnoErr, he1', ↓reduceIte]
  try wp_auto
  by_cases h20 : e1 = W64 20
  · subst h20
    try simp only [decide_true, Bool.not_true]
    ihave #HeOk := (OsErr.errno (E := errReadable (GF := GF) (hG := hG)) e h0) $$ Hsys
    isimp only [errnoErr, h0, ↓reduceIte] at HeOk
    iapply wp_fupd
    try wp_auto
    wp_alloc pe as Hpe
    iStructNamed Hpe
    ipersist Op
    ipersist Path
    ipersist Err
    ihave #Hrd := (OsErr.pathErr (E := errReadable (GF := GF) (hG := hG)) pe _ _ _) $$ Op Path Err HeOk
    try wp_auto
    imodintro
    iapply HΦ
    isplitr
    · iapply (errReadableOrNil_of _) $$ Hrd
    iframe
    (first | (iexists hc; isplitl [Hpin]; iexact Hpin; isplitl []; iexact Hlbc; ipureintro; exact hok) | (isplitl []; iexact Hlbc; ipureintro; exact hok))
  · try simp only [decide_eq_false h20, Bool.not_false]
    ihave #HeOk := (OsErr.errno (E := errReadable (GF := GF) (hG := hG)) e1 he1') $$ Hsys
    isimp only [errnoErr, he1', ↓reduceIte] at HeOk
    iapply wp_fupd
    try wp_auto
    wp_alloc pe as Hpe
    iStructNamed Hpe
    ipersist Op
    ipersist Path
    ipersist Err
    ihave #Hrd := (OsErr.pathErr (E := errReadable (GF := GF) (hG := hG)) pe _ _ _) $$ Op Path Err HeOk
    try wp_auto
    imodintro
    iapply HΦ
    isplitr
    · iapply (errReadableOrNil_of _) $$ Hrd
    iframe
    (first | (iexists hc; isplitl [Hpin]; iexact Hpin; isplitl []; iexact Hlbc; ipureintro; exact hok) | (isplitl []; iexact Hlbc; ipureintro; exact hok))

end proof

end snapSteps
end EtcdGrove
end Perennial

end
