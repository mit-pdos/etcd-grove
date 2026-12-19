/- Keep the reader lock across Defrag, including the deferred unlock.
Three Go steps pay for the three possible backend write-backs. -/
module
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Defragment
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvDfLive
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Defrag
public import Proof.ReceiptTactics

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

private theorem df_reader_mode (d : mvcc.KBReal) (path : GoString) (crash : Bool) :
    srvBeDf (GF := GF) d path crash ⊢
      ∃ md : backend.BMode .hasLC GF, ⌜md.tagOf.isSome = crash⌝ ∗ srvBeDfAt d path md := by
  cases crash
  · iintro H; iexists backend.BMode.plain; isplitr
    · ipureintro; rfl
    iExactEq H; rfl
  · exact .rfl

set_option hygiene false in
local macro "df_receipt" H:ident C:ident : tactic => `(tactic| (
  wp_to_resolve
  wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
  iapply wp_go_step_receipt'
  case hv => exact isPanic_intoVal _
  inext
  iintro $H:ident $C:ident
  iapply wp_value'))

theorem EtcdServer.Defragment.wp_proof
    (hDef : backend.backend.Defrag.spec (GF := GF) (hG := hG)) :
    EtcdServer.Defragment.spec (GF := GF) (hG := hG) := by
  intro hT hR s E γp ql
  wp_start as ⟨Hrd, Hlv, Hlt, #Hready, #Hpool⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hbackend : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  iunfold srvDfReady at Hready
  icases Hready with ⟨%γs, %path, %Tn, %P, %crash, #Hcell, #Hlend⟩
  iunfold srvBemuReaderAt at Hrd
  wp_auto_lc 2
  wp_apply +noauto wp_with_defer as %defer defer
  wp_to_instr
  wp_alloc_auto
  wp_take_receipt as Hr1
  wp_apply +noauto sync.RWMutex.wp_RLock $$ [$Hrd] as ⟨Hlk, HP⟩
  df_receipt Hr2 Hlc3
  iunfold bemuP at HP
  icases HP with ⟨%d, Hb, Hg, #Hro, Hop, Hdf⟩
  df_receipt Hr3 Hlc4
  icases Hop with (Hop | #Hclosed)
  rotate_left
  · iexfalso
    ihave %he := dghostVar_agree E.γlv false (.own ql) true .discard $$ Hlv Hclosed
    cases he
  imod srvDfCell_read s E.γbe E.γlv γs path Tn P d _ ql crash
    $$ [$Hcell $Hb $Hg $Hlv $Hlc1] with ⟨Hb, Hg, Hlv, %d', %he, #Hcur⟩
  icases df_reader_mode d' path crash $$ Hcur with ⟨%md, %hm, #Hcur'⟩
  iunfold srvBeDfAt at Hcur'
  icases Hcur' with ⟨%gx, %Pk, %Pkh, %Sv, %Pr, %Hk, #Hbe, #Hci, #Htag, #Hkeys, #Hfile, #Hread⟩
  have hγ : d.γB = d'.γB := congrArg Prod.fst he
  have hbe : d.be = d'.be := congrArg Prod.snd he
  isimp only [he] at Hg
  isimp only [hγ] at Hop
  isimp only [hbe] at Hb
  imod srvWTPool_take_extra_d E γp d' _ $$ Hpool Hr1 Hlc2 Hg with ⟨Ht1, Hg⟩
  imod srvWTPool_take_extra_d E γp d' _ $$ Hpool Hr2 Hlc3 Hg with ⟨Ht2, Hg⟩
  imod srvWTPool_take_extra_d E γp d' _ $$ Hpool Hr3 Hlc4 Hg with ⟨Ht3, Hg⟩
  ihave #Hl := Hlend $$ %d' %md %ql %hm
  try wp_auto
  rw [hbe]
  wp_apply (hDef d'.γB d'.P _ Pk Pkh Sv Pr Hk md d'.be _ path (srvDfLoan s E.γbe E.γlv d' ql))
    $$ [$Hbe $Hci $Htag $Hop $Ht1 $Ht2 $Ht3 $Hlt $Hread $Hkeys $Hfile $Hl Hb Hg Hlv]
    as %err ⟨Hfmt, Hop, Hlt, Hloan⟩
  · iunfold srvDfLoan; iframe
  iunfold srvDfLoan at Hloan
  icases Hloan with ⟨Hb, Hg, Hlv⟩
  try wp_auto
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hb Hg Hop Hdf] as Hrd
  · inext; iunfold bemuP; iexists d
    isimp only [he, hbe, hγ]; iframe Hb Hg Hro Hop Hdf
  iapply HΦ
  iunfold srvBemuReaderAt
  iframe Hfmt Hrd Hlv Hlt

end Perennial.EtcdGrove
end
