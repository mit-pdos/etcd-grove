/-
The proof of `Spec/os/Mkdir.lean`. `os.Mkdir` is Go's (since 2026-11-24, Go-model overlays S5):
`ignoringEINTR` around a closure calling `syscall.Mkdir`, whose model (`models/syscall/model.go`) asks
`PathKind` and, below a root, runs the stub `fsMkdir` (`CallBegin`, then the extension's `Mkdir`).
`os.Mkdir.wp_proofTree` is that code for a path below a root, for any per-attempt resource (`os.mkdirAttempt`:
one `fsMkdir`); `os.Mkdir.wp_proofNotTree` for a root or an ancestor of one (no step). Each attempt is a
`CallBegin` with the whole call permission. Before the `mkdir` took effect, an attempt opens the
atomic update around the step (`wp_au_step`; the claim whole, `wp_osMkdirS`): an `EINTR` with no
effect aborts, any other result commits. After it took effect, the name holds the new directory in
the caller's fraction and a retry fails (`wp_osMkdirS_some`).
-/
module

public import Proof.errors.OsErr
public import Spec.os.Mkdir
public import Proof.os.PkgInit
public import Proof.os.ErrorOk
public import Proof.os.ErrnoPathErr
public import Proof.os.SharedExt
public import Proof.os.MkdirParts
public import GooseLang.Ext.Fs.TreeSharedNewDir

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- `wp_proofSnc` for any predicate of the error that the OS's errors meet (`OsErr`). -/
theorem os.Mkdir.wp_proofSncErr (E : GoInterface → IProp GF) [OsErr E] : os.Mkdir.specSncErr E (GF := GF) (hG := hG) := by
  intro d b perm R j N dq h q r Q hb hbN hn hq hmo
  wp_start_folded as ⟨#Hos, #Hsi, Hp, Hperm, Hn, Hau⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  icases osPathS_pathIn_keep R d dq j $$ Hp with ⟨%hpd, Hp⟩
  have hpin : PathIn R (child d b) := pathIn_child hpd.2 hb
  have htn : RootsTreeName R (child d b) := os.treeName_child hpd.2 hb
  imod osLogLb_0 with #Hlb
  wp_apply (os.Mkdir.wp_proofTreeErr E R (child d b) perm
    iprop(osPathS R d dq j ∗ osCallPerm (callKey R d) 1 ∗
      ((osAUnc (osNames j N (DFrac.own r) h)
            (fun o => iprop(mkOutN j N b h (DFrac.own r) o ∗ mkNew o)) Q ∗
          osNames j N (DFrac.own q) h) ∨
        (∃ xs, Q (some xs) ∗ mkOutN j N b h (DFrac.own q) (some xs))))
    (fun e => iprop(osPathS R d dq j ∗ osCallPerm (callKey R d) 1 ∗
      ∃ o, ⌜e = 0 → o.isSome⌝ ∗ Q o ∗ mkOutN j N b h (DFrac.own q) o))
    hpin htn hmo) $$ [Hp Hperm Hn Hau] as %err ⟨#Hok, %e, ⟨Hp, Hperm, %o, %ho, HQ, Hout⟩, %he⟩
  · iframe; iframe #
    isplitl [Hn Hau]
    · ileft; iframe
    iintro !>
    unfold os.mkdirAttempt
    iintro %m %Φ' ⟨Hp, Hperm, HSt⟩ HΦ'
    icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
    wp_stub syscall.fsMkdir.impl
    wp_apply +noauto wp_osCallBeginS R _ 1 0 CoPset.subseteq_top CoPset.subseteq_top
      $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
    iclear Hls
    icases HSt with (⟨Hau, Hn⟩ | ⟨%xs, HQ, Hout⟩)
    · wp_apply +noauto (wp_aunc_step "Mkdir" _ (osNames j N (DFrac.own r) h)
        (fun o => iprop(mkOutN j N b h (DFrac.own r) o ∗ mkNew o)) Q) $$ Hau [Hn Hk Hp HΦ']
      iintro Hr
      ihave Hw := (osNames_join j _ q r h hq).1 $$ [Hn Hr]
      · iframe
      iapply wp_fupd
      iapply wp_osMkdirS R d b j N dq h t s0 hb hbN hn osN_sub_au osShN_sub_au $$ Hos Hsi Hp Hw Hk
      iintro %e Hperm Hp Hres
      icases Hres with (⟨%he, Hw⟩ | ⟨%x, %J, Hlog, Hw, HJ⟩)
      · imodintro
        icases (osNames_join j _ q r h hq).2 $$ Hw with ⟨Hn, Hr⟩
        by_cases he4 : e = W64 4
        · ileft
          iframe Hr
          iintro Hau
          iapply HΦ'
          ileft
          isplitr
          · ipureintro; exact he4
          iframe
          ileft; iframe
        · iright
          iexists none
          isplitl [Hr]
          · dsimp only [mkOutN, mkNew]; iframe
          iintro HQ
          iapply HΦ'
          iright
          isplitr
          · ipureintro; exact he4
          (try dsimp only)
          iframe
          (try iexists none)
          dsimp only [mkOutN]
          iframe
          ipureintro; intro h0; exact absurd h0 he
      · icases (osNames_join j _ q r _ hq).2 $$ Hw with ⟨Hn, Hr⟩
        unfold osLogged
        icases Hlog with ⟨%hst, #He, #Hl⟩
        -- the new directory's crash value (`mkNew`), from the shared invariant (`osShN` is in the mask)
        imod osNames_newDir_fresh R j b J s0 x osShN_sub_au $$ Hsi He HJ with HJ
        imodintro
        iright
        iexists some (x, s0, J)
        isplitl [Hr HJ]
        · dsimp only [mkOutN, mkNew, mkEnt, osLogged]; iframe; iframe #; ipureintro; exact hst
        iintro HQ
        ihave Hout : mkOutN j N b h (DFrac.own q) (some (x, s0, J)) $$ [Hn]
        · dsimp only [mkOutN, mkEnt, osLogged]; iframe; iframe #; ipureintro; exact hst
        iapply HΦ'
        by_cases he4 : e = W64 4
        · ileft
          isplitr
          · ipureintro; exact he4
          iframe
          iright; iexists (x, s0, J); iframe
        · iright
          isplitr
          · ipureintro; exact he4
          (try dsimp only)
          iframe
          (try iexists some (x, s0, J))
          (try iframe)
          ipureintro; intro _; rfl
    · obtain ⟨x, sx, J⟩ := xs
      isimp only [mkOutN, osLogged] at Hout
      icases Hout with ⟨⟨%hst, #He, #Hl⟩, Hn⟩
      have hsome : ((h.log x (mkEnt j b J sx) (restrictN N (<[b := .dir J]> h.cur))).cur !! b).isSome := by
        simp only [NamesH.log]; rw [restrictN_lookup _ _ _ hbN, GMap.lookup_insert]; rfl
      wp_apply +noauto wp_osMkdirS_some R d b j N dq (DFrac.own q) _ t s0 1 hb hbN hsome
        CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk as %e %he Hperm Hp Hn
      ihave Hout : mkOutN j N b h (DFrac.own q) (some (x, sx, J)) $$ [Hn]
      · dsimp only [mkOutN, osLogged]; iframe; iframe #; ipureintro; exact hst
      iapply HΦ'
      by_cases he4 : e = W64 4
      · ileft
        isplitr
        · ipureintro; exact he4
        iframe
        iright; iexists (x, sx, J); iframe
      · iright
        isplitr
        · ipureintro; exact he4
        (try dsimp only)
        iframe
        (try iexists some (x, sx, J))
        (try iframe)
        ipureintro; intro _; rfl
  iapply HΦ
  iframe Hok
  iframe
  (try iexists o)
  (try iframe)
  ipureintro; intro hnil; exact ho (he.2.1 hnil)

theorem os.Mkdir.wp_proofSnc : os.Mkdir.specSnc (GF := GF) (hG := hG) :=
  os.Mkdir.wp_proofSncErr (fmtErrorOk (GF := GF) (hG := hG))

/-- `specS` from `specSnc`: an `osAU` is an `osAUnc`. -/
theorem os.Mkdir.wp_proofS : os.Mkdir.specS (GF := GF) (hG := hG) := by
  intro d b perm R j N dq h q r Q hb hbN hn hq hmo
  iintro %Φ ⟨#Hpk, #Hos, #Hsi, Hp, Hperm, Hn, Hau⟩ HΦ
  iapply os.Mkdir.wp_proofSnc d b perm R j N dq h q r Q hb hbN hn hq hmo $$ [Hp Hperm Hn Hau] HΦ
  iframe Hpk Hos Hsi Hp Hperm Hn
  iapply osAU_osAUnc $$ Hau

end proof

end EtcdGrove
end Perennial
