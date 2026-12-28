/- Loading a live defrag cell at startup and reading its current backend. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvDfTmp

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode Fs backend etcd_dist.Skel

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]

theorem srvBeDfAt_mode (d : mvcc.KBReal) (path : GoString) (md : BMode .hasLC GF) :
    srvBeDfAt d path md ⊢ srvBeDf d path md.tagOf.isSome := by
  cases md with
  | plain => simp only [srvBeDf, BMode.tagOf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
  | crash i0 KB IC Out gic gout γt gq he ht =>
    simp only [srvBeDf, BMode.tagOf, Option.isSome_some, ↓reduceIte]
    iintro H
    iexists BMode.crash i0 KB IC Out gic gout γt gq he ht
    iframe H
    ipureintro; rfl

/-- Fresh and restarted servers install the same free state. The path
comes from the open, the permit identifies the current writer. -/
theorem srvDfCell_alloc (s : Loc) (γbe γlv : GName) (path : GoString) (Tn : IProp GF)
    (P : BNames → IProp GF) (d : mvcc.KBReal) (md : BMode .hasLC GF) (J : Ino) (E : CoPset)
    (qd : Qp := (1 : Qp).half.half) :
    dghostVar γbe (.own qd) (bkKey d) ∗ srvBeDfAt d path md ∗
      bPathQ d.γB.db path (srvDfPathQ md.tagOf.isSome) J ∗ Tn ∗ P d.γB ⊢ |={E}=>
      ∃ γs : GName, srvDfCellQ s γbe γlv γs path Tn P md.tagOf.isSome qd := by
  iintro ⟨Hg, #Hdf, Hp, HT, HP⟩
  ihave #Hbe := srvBeDfAt_mode d path md $$ Hdf
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γs, Hs⟩
  imod inv_alloc srvDfN E (srvDfBody s γbe γlv γs path Tn P md.tagOf.isSome qd)
    $$ [Hg Hs Hp HT HP] with #Hi
  · inext; iunfold srvDfBody; iexists d; iframe Hg; ileft; iframe Hbe Hs HT HP
    iexists J; iexact Hp
  imodintro; iexists γs; iunfold srvDfCellQ; iexact Hi

/-- Holding the server's backend read lock rules out the writing state.
The live flag excludes the closed state even when Cleanup has begun. -/
theorem srvDfCell_read (s : Loc) (γbe γlv γs : GName) (path : GoString) (Tn : IProp GF)
    (P : BNames → IProp GF) (d : mvcc.KBReal) (qg ql : Qp) (crash : Bool) :
    srvDfCell s γbe γlv γs path Tn P crash ∗
      srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be ∗
      dghostVar γbe (.own qg) (bkKey d) ∗ dghostVar γlv (.own ql) false ∗ £ 1 ={⊤}=∗
      srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be ∗
      dghostVar γbe (.own qg) (bkKey d) ∗ dghostVar γlv (.own ql) false ∗
      ∃ d' : mvcc.KBReal, ⌜bkKey d = bkKey d'⌝ ∗ srvBeDf d' path crash := by
  iintro ⟨#Hc, Hbe, Hg, Hlv, Hlc⟩
  iunfold srvDfCell at Hc
  icases Hc with ⟨%qd, #Hc⟩
  iunfold srvDfCellQ at Hc
  iinv Hc with Hb Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvDfN) $$ Hlc Hb with Hb
  iunfold srvDfBody at Hb
  icases Hb with ⟨%d', Hg', Hst⟩
  icombine Hg Hg' gives %Hag
  obtain ⟨-, he⟩ := Hag
  icases Hst with (⟨#Hdf, H⟩ | ⟨#Hdf, H⟩ | ⟨-, Hw⟩ | #Hcl)
  · imod Hclose $$ [Hg' H] with -
    · inext; iunfold srvDfBody; iexists d'; iframe Hg'; ileft; iframe Hdf; iexact H
    imodintro; iframe Hbe Hg Hlv; iexists d'; iframe Hdf; ipureintro; exact he
  · imod Hclose $$ [Hg' H] with -
    · inext; iunfold srvDfBody; iexists d'; iframe Hg'; iright; ileft; iframe Hdf; iexact H
    imodintro; iframe Hbe Hg Hlv; iexists d'; iframe Hdf; ipureintro; exact he
  · iexfalso
    icases (typedPointsto_iface_valid (GF := GF) (srvBeAddr s) (srvBeIface d'.be) (srvBeIface d.be) (.own 1)
       (.own sync.rfrac.half)) $$ [$Hw $Hbe] with %Hv
    exact absurd Hv (dfrac_own_one_op_invalid _)
  · iexfalso
    ihave %Hf := dghostVar_agree γlv false (.own ql) true .discard $$ Hlv Hcl
    cases Hf

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] [go.BasicIntoValInj]

/-- The temporary names and the member's permit can be lent independently.
The member chooses its rename witness from the current permit. -/
theorem srvDfCell_lend_crash (s : Loc) (γbe γlv γs : GName) (sd : GoString)
    (P : BNames → IProp GF) (d : mvcc.KBReal) (md : BMode .hasLC GF) (hmd : md.tagOf.isSome)
    (hTo : ∀ J : Ino, P d.γB ∗ bPathQ d.γB.db (child sd go!"db") (1 : Qp).half J ⊢ |={⊤}=>
      ∃ U : IProp GF, dfPathC d.γB md (child sd go!"db") J U ∗ (U -∗ P d.γB))
    (qg ql : Qp) :
    srvDfCell s γbe γlv γs (child sd go!"db") (tmpCell hG.goose_localGS sd) P true ⊢
      dfLend d.γB md (child sd go!"db")
        iprop(srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be ∗
          dghostVar γbe (.own qg) (bkKey d) ∗ dghostVar γlv (.own ql) false) := by
  iintro #Hc
  iapply srvDfCell_lend_with s γbe γlv γs (child sd go!"db") (tmpCell hG.goose_localGS sd) P
    d md (fun _ _ U => iprop(U -∗ P d.γB)) iprop(True) _ _ qg ql $$ []
  · intro J
    simp only [hmd, srvDfPathQ, dfgDirM, ↓reduceIte]
    iintro ⟨-, HT, HP, Hp⟩
    imod (hTo J) $$ [$HP $Hp] with ⟨%U, Hpath, Hback⟩
    icases (tmpCell_lend sd).1 $$ HT with ⟨%j, Hdir⟩
    imodintro; iexists j, (⟨∅, [], ∅⟩ : NamesH), U
    iframe Hpath Hdir Hback
  · intro J j h U
    cases md <;> simp only [BMode.tagOf, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      srvDfPathQ, dfgDirM, dfPathOut, ↓reduceIte] at hmd ⊢
    iintro ⟨Hback, ⟨Hp, HU⟩, Hdir⟩
    ihave HP := Hback $$ HU
    imodintro; iframe HP
    isplitl [Hdir]
    · iapply (tmpCell_lend sd).2 $$ [Hdir]; iexists j; iexact Hdir
    iexists J; iexact Hp
  · isimp only [hmd]; iframe Hc; iintro !>; itrivial

end Perennial.EtcdGrove
end
