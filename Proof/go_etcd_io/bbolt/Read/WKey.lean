/-
A key the writer's searches take (maintainer R's U6g item 4): `keyR` over the writer's base view
(caller-owned bytes at a fraction, or bytes of the view), given back, in place of a persistent
`srcOwn` key; its bytes read through the view's cells.
-/
module

public import Proof.go_etcd_io.bbolt.Read.WCtx
public import Proof.go_etcd_io.bbolt.Read.Src
public import Proof.go_etcd_io.bbolt.Read.WQ

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section wkey
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **A key's bytes, read** through the view's cells (a view key) or its owner's share, and back. -/
theorem keyR_cells_acc (q : Qp) (v : View) (hb : 0 < v.base.addr) (key : GoSlice) (kr : KeyR)
    (kb : List w8) (hp : kr.plain) :
    keyR (GF := GF) v key kr kb ∗ viewCells q v ⊢ ∃ dk : DFrac, key ↦*{dk} kb ∗
      (key ↦*{dk} kb -∗ keyR v key kr kb ∗ viewCells q v) := by
  cases kr with
  | loan _ _ _ => exact hp.elim
  | heap dk =>
    simp only [keyR]
    iintro ⟨Hk, Hc⟩
    iexists dk
    iframe Hk
    iintro Hk
    iframe
  | view =>
    simp only [keyR]
    iintro ⟨%Hin, Hc⟩
    icases srcOwn_acc q v key Src.view kb Src.live_view hb $$ [Hc] with ⟨%dk, Hk, Hkb⟩
    · iframe; unfold srcOwn; ipureintro; exact Hin
    iexists dk
    iframe Hk
    iintro Hk
    icases Hkb $$ Hk with ⟨-, Hc⟩
    iframe
    ipureintro; exact Hin

/-- **A page's bytes and a key's, through their sources and the view's cells**, and back
(`cells_page_key_acc` with a `keyR` key). -/
theorem cells_page_keyR_acc (q : Qp) (v : View) (hb : 0 < v.base.addr) (pa : Loc) (s : Src)
    (pg : List w8) (key : GoSlice) (kr : KeyR) (kb : List w8) (hp : kr.plain) :
    srcLoc (GF := GF) v pa s pg ∗ keyR v key kr kb ∗ viewCells q v ⊢ ∃ dq dk,
      bytesPointsto pa dq pg ∗ key ↦*{dk} kb ∗
      (bytesPointsto pa dq pg -∗ key ↦*{dk} kb -∗ keyR v key kr kb ∗ viewCells q v) := by
  iintro ⟨#Hs, Hk, Hc⟩
  icases (viewCells_halves q v).1 $$ Hc with ⟨Hc1, Hc2⟩
  icases Write.srcLoc_acc q.half v pa s pg $$ [Hc1] with ⟨%dq, Hp, Hpb⟩
  · iframe; iframe #
  icases keyR_cells_acc q.half v hb key kr kb hp $$ [Hk Hc2] with ⟨%dk, Hkey, Hkb⟩
  · iframe
  iexists dq, dk
  iframe Hp Hkey
  iintro Hp Hkey
  ihave Hc1 := Hpb $$ Hp
  icases Hkb $$ Hkey with ⟨Hk, Hc2⟩
  iframe Hk
  iapply (viewCells_halves q v).2
  iframe

/-- **A key's bytes, read** through the sources' resource (R6: a lent key through the ledger),
and back. -/
theorem keyR_srcRes_acc (g : GName) (qc ql : Qp) (v : View) (hb : 0 < v.base.addr) (key : GoSlice)
    (kr : KeyR) (kb : List w8) (hk : kr.at g) :
    keyR (GF := GF) v key kr kb ∗ srcRes g qc ql v ⊢ ∃ dk : DFrac, key ↦*{dk} kb ∗
      (key ↦*{dk} kb -∗ keyR v key kr kb ∗ srcRes g qc ql v) := by
  unfold srcRes
  iintro ⟨Hk, Hc, Ha⟩
  icases keyR_ln_plain g ql v key kr kb hk $$ [Hk Ha] with ⟨%kr', %hp, Hk, Hkb⟩
  · iframe
  icases keyR_cells_acc qc v hb key kr' kb hp $$ [Hk Hc] with ⟨%dk, Hb, Hcb⟩
  · iframe
  iexists dk
  iframe Hb
  iintro Hb
  icases Hcb $$ Hb with ⟨Hk, Hc⟩
  icases Hkb $$ Hk with ⟨Hk, Ha⟩
  iframe

/-- **A page's bytes and a key's, through their sources and the sources' resource**, and back. -/
theorem srcRes_page_keyR_acc (g : GName) (qc ql : Qp) (v : View) (hb : 0 < v.base.addr) (pa : Loc)
    (s : Src) (pg : List w8) (key : GoSlice) (kr : KeyR) (kb : List w8) (hk : kr.at g) :
    srcLoc (GF := GF) v pa s pg ∗ keyR v key kr kb ∗ srcRes g qc ql v ⊢ ∃ dq dk,
      bytesPointsto pa dq pg ∗ key ↦*{dk} kb ∗
      (bytesPointsto pa dq pg -∗ key ↦*{dk} kb -∗ keyR v key kr kb ∗ srcRes g qc ql v) := by
  unfold srcRes
  iintro ⟨#Hs, Hk, Hc, Ha⟩
  icases keyR_ln_plain g ql v key kr kb hk $$ [Hk Ha] with ⟨%kr', %hp, Hk, Hkb⟩
  · iframe
  icases cells_page_keyR_acc qc v hb pa s pg key kr' kb hp $$ [Hk Hc] with ⟨%dq, %dk, Hp, Hb, Hcb⟩
  · iframe; iframe #
  iexists dq, dk
  iframe Hp Hb
  iintro Hp Hb
  icases Hcb $$ Hp Hb with ⟨Hk, Hc⟩
  icases Hkb $$ Hk with ⟨Hk, Ha⟩
  iframe

/-- **The view's cells and the ledger, out of `wtxW`** (R6), and back. -/
theorem wtxW_srcRes_acc (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) :
    wtxW (GF := GF) K tx r m X ⊢ ⌜0 < X.v.base.addr⌝ ∗ srcRes r.n.loan wq 1 X.v ∗
      (srcRes r.n.loan wq 1 X.v -∗ wtxW K tx r m X) := by
  unfold wtxW wtxCore srcRes loanL
  iintro ⟨⟨#Hpkg, #Hcore, %Hr, #Hreg, Hh, Hfills, Hbk, Hnl, Hdb, Hview, Hs, %Hla, Ha⟩, Hc,
    ⟨%l, Hmf, %Hl⟩⟩
  ihave %Hnn := mapFields_base_nonnull _ _ _ _ $$ Hmf
  iframe Hc Ha
  isplitr
  · ipureintro; exact Hnn
  iintro ⟨Hc, Ha⟩
  iframe; iframe #
  isplitr
  · ipureintro; exact ⟨Hr, Hla⟩
  ipureintro; exact Hl

/-- **The view's cells and the ledger, out of `wtxWQ`** (R6), and back. -/
theorem wtxWQ_srcRes_acc (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX) :
    wtxWQ (GF := GF) K tx r m q X ⊢ ⌜0 < X.v.base.addr⌝ ∗ srcRes r.n.loan (QpMul q wq) q X.v ∗
      (srcRes r.n.loan (QpMul q wq) q X.v -∗ wtxWQ K tx r m q X) := by
  unfold wtxWQ wtxCoreQ srcRes loanL
  iintro ⟨⟨#Hpkg, #Hcore, %Hr, #Hreg, Hh, Hfills, Hbk, Hnl, Hdb, Hview, Hs, %Hla, Ha⟩, Hc,
    ⟨%l, Hmf, %Hl⟩⟩
  ihave %Hnn := mapFields_base_nonnull _ _ _ _ $$ Hmf
  iframe Hc Ha
  isplitr
  · ipureintro; exact Hnn
  iintro ⟨Hc, Ha⟩
  iframe; iframe #
  isplitr
  · ipureintro; exact ⟨Hr, Hla⟩
  ipureintro; exact Hl

/-- **A live node, the view's cells and the ledger, out of `wtxWQ`** (R6), and back. -/
theorem wtxWQ_node_srcRes_acc (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX)
    (bl : Loc) (B : BRec) (n : Loc) (rn : NRec) (hb : X.t.bs !! bl = some B)
    (hn : B.ns !! n = some rn) (hl : n ∈ X.live) :
    wtxWQ (GF := GF) K tx r m q X ⊢ ⌜0 < X.v.base.addr⌝ ∗
      objOwn X.v n (DFrac.own q) true (.node bl rn) ∗ srcRes r.n.loan (QpMul q wq) q X.v ∗
      (objOwn X.v n (DFrac.own q) true (.node bl rn) -∗ srcRes r.n.loan (QpMul q wq) q X.v -∗
        wtxWQ K tx r m q X) := by
  unfold wtxWQ wtxCoreQ srcRes loanL
  iintro ⟨⟨#Hpkg, #Hcore, %Hr, #Hreg, Hh, Hfills, Hbk, Hnl, Hdb, Hview, Hs, %Hla, Ha⟩, Hc,
    ⟨%l, Hmf, %Hl⟩⟩
  ihave %Hnn := mapFields_base_nonnull _ _ _ _ $$ Hmf
  icases wtxHeap_live_node_acc tx (DFrac.own q) X bl B n rn hb hn hl $$ Hh with ⟨Ho, Hback⟩
  iframe Ho Hc Ha
  isplitr
  · ipureintro; exact Hnn
  iintro Ho ⟨Hc, Ha⟩
  ihave Hh := Hback $$ Ho
  iframe; iframe #
  isplitr
  · ipureintro; exact ⟨Hr, Hla⟩
  ipureintro; exact Hl

/-- **A key and a live slice's bytes, read together** out of `wtxW` (the key caller-owned or the
view's), and back (`bytes.Equal(name, k)` after a writer's search). -/
theorem wtxW_keyR_src_acc (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) (key : GoSlice)
    (kr : KeyR) (kb : List w8) (s : GoSlice) (sr : Src) (bs : List w8) (hs : sr.live)
    (hk : kr.at r.n.loan) :
    wtxW (GF := GF) K tx r m X ∗ keyR X.v key kr kb ∗ srcOwn X.v s sr bs ⊢
      ∃ d1 d2 : DFrac, key ↦*{d1} kb ∗ s ↦*{d2} bs ∗
        (key ↦*{d1} kb -∗ s ↦*{d2} bs -∗ wtxW K tx r m X ∗ keyR X.v key kr kb) := by
  iintro ⟨Hw, Hk, #Hs⟩
  icases wtxW_srcRes_acc K tx r m X $$ Hw with ⟨%Hbase, Hc, Hwb⟩
  iunfold srcRes at Hc
  icases Hc with ⟨Hc, Ha⟩
  icases keyR_ln_plain r.n.loan 1 X.v key kr kb hk $$ [Hk Ha] with ⟨%kr', %hp, Hk, Hkb⟩
  · iframe
  icases (viewCells_halves wq X.v).1 $$ Hc with ⟨Hc1, Hc2⟩
  icases keyR_cells_acc wq.half X.v Hbase key kr' kb hp $$ [Hk Hc1] with ⟨%d1, H1, Hb1⟩
  · iframe
  icases viewCells_src_acc wq.half X.v Hbase s sr bs hs $$ [Hc2] with ⟨%d2, H2, Hb2⟩
  · iframe; iframe #
  iexists d1, d2
  iframe H1 H2
  iintro H1 H2
  icases Hb1 $$ H1 with ⟨Hk, Hc1⟩
  ihave Hc2 := Hb2 $$ H2
  icases Hkb $$ Hk with ⟨Hk, Ha⟩
  iframe Hk
  iapply Hwb
  iunfold srcRes
  iframe Ha
  iapply (viewCells_halves wq X.v).2
  iframe

/-- **A key's bytes** out of `wtxW` and back. -/
theorem wtxW_keyR_acc (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) (key : GoSlice)
    (kr : KeyR) (kb : List w8) (hk : kr.at r.n.loan) :
    wtxW (GF := GF) K tx r m X ∗ keyR X.v key kr kb ⊢
      ∃ d1 : DFrac, key ↦*{d1} kb ∗ (key ↦*{d1} kb -∗ wtxW K tx r m X ∗ keyR X.v key kr kb) := by
  iintro ⟨Hw, Hk⟩
  icases wtxW_srcRes_acc K tx r m X $$ Hw with ⟨%Hbase, Hc, Hwb⟩
  icases keyR_srcRes_acc r.n.loan wq 1 X.v Hbase key kr kb hk $$ [Hk Hc] with ⟨%d1, H1, Hb1⟩
  · iframe
  iexists d1
  iframe H1
  iintro H1
  icases Hb1 $$ H1 with ⟨Hk, Hc⟩
  iframe Hk
  iapply Hwb; iexact Hc

-- `hdlFrags`, `hdlFrags_lookup`, `hdlFrags_insert`: moved to `Inv/Tx` (U6w; `wtxCore` holds them).

end wkey

end bbolt
end EtcdGrove
end Perennial
