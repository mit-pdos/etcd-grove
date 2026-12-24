/-
A logger that writes nothing below `FatalLevel` (`zapLoggerAt m`, `5 ≤ m`: what `zap.Config.Build` gives at level `fatal`) is a
`zapLoggerOk` logger: its core logs nothing at the lower levels, and `Fatal` exits on every logger with its fields
(`zap.fatalExits`), as `Logger.Fatal.specWrites` says.
-/
module

public import Spec.go_uber_org.zap.Logger__FatalWrites

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem zapcore.fatalOnly_of_coreOk (m : Int) (hm : 5 ≤ m) (core : GoInterface) :
    zapcore.coreOk (GF := GF) m core ⊢ zapcore.fatalOnly core := by
  unfold zapcore.coreOk zapcore.fatalOnly
  iintro ⟨%ci, %hc, #HE, #HC⟩
  iintro %w %hw
  unfold zapcore.silentAt
  iexists ci
  isplitr
  · ipureintro; exact hc
  isplitl []
  · iintro !> %Φ - HΦ
    wp_apply HE as %b %hb
    cases b
    · iapply HΦ; itrivial
    · have := hb rfl; omega
  · iintro %ent %he !> %Φ - HΦ
    wp_apply HC as %ce Hce
    icases Hce with (%hn | ⟨%hl, -⟩)
    · subst hn
      iapply HΦ; itrivial
    · rw [he] at hl; omega

theorem zapLoggerAt_ok (wp_Fatal : zap.Logger.Fatal.specWrites (GF := GF) (hG := hG)) (m : Int) (hm : 5 ≤ m) (l : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapLoggerAt m l ⊢ zapLoggerOk l := by
  unfold zapLoggerAt zapLoggerOk
  iintro ⟨#Hpkg, %Hnn, #H⟩
  isplitr
  · ipureintro; exact Hnn
  imodintro
  unfold zap.loggerW
  icases H with ⟨⟨%co, %k, #Hco, #Hcok, %hk, #Hw⟩, #Hdev, ⟨%ac, #Hac⟩, #Hpan, #Hfat, #Hname, #Hclk, ⟨%eo, #Heo⟩, ⟨%ast, #Hast⟩, #Hk⟩
  unfold zap.loggerB
  iexists co, ac, eo, ast
  isplitl []
  · unfold zap.loggerFields; iframe #
  isplitl []
  · iapply zapcore.fatalOnly_of_coreOk k (by omega) co
    iexact Hcok
  iright
  unfold zap.fatalExits
  iintro !> %B %l' %msg %fields %fs %dq %R %Hnn' #Hf !> %Φ Hfs HΦ
  unfold zap.loggerFields
  icases Hf with ⟨#Fco, #Fdev, #Fac, #Fpan, #Ffat, #Fname, #Fclk, #Feo, #Fast, #Fk⟩
  ihave #HwF := zap.writerOk_clone _ l l' eo ast $$ [$Heo $Hast $Feo $Fast $Hw]
  wp_apply wp_Fatal m B l' msg fields fs dq R $$ [Hfs] as %r Hr
  · iframe Hfs
    isplitr
    · ipureintro; exact Hnn'
    unfold zap.loggerW
    iframe #
    ipureintro; exact hk
  iexfalso; iexact Hr

end proof

end EtcdGrove
end Perennial
