/-
Lean-first (no Rocq counterpart).

The proof of `send`: the header (`enc.u64`) and the body appended, the write deadline set
(`deadline_w_au`, its result ignored), then one `Write` of the frame (`write_acc`, as `remote`'s
`writeAll`); `true` only if the write reports no error, so all of the frame went out.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.send
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__u64
public import Net.Spec.net.Conn__Write
public import Net.Spec.net.Conn__SetWriteDeadline
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Time__Add
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.net.wire.Pkg
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)
open Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [π : NetProtoGS]

theorem send.wp_proof (wp_u64 : enc.u64.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG)) (wp_Add : time.Time.Add.spec (GF := GF) (hG := hG))
    (wp_SetWriteDeadline : net.Conn.SetWriteDeadline.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG)) :
    send.spec (GF := GF) (hG := hG) := by
  intro c cn s a P W b bs dq
  unfold net.isConn
  wp_start as ⟨⟨%t, %la, %ra, %Hct, #Hc⟩, Hb, Htok, #HP⟩
  imod machineClockLb_min with #Hmclk
  subst Hct
  ihave #Hpoll : (isPkgInit (PROP := IProp GF) pkg_id.internal.poll) $$ []
  · iPkgInit
  ihave #Hed := github_com.mit_pdos.etcd_grove.examples.net.wire.ed_of_poll $$ Hpoll
  icases Hed with ⟨%ed, #Hed⟩
  ihave %Hlen := ownSlice_len $$ Hb
  wp_auto
  ihave He : encOwn e_ptr [] $$ [e]
  · unfold encOwn
    iexists _
    iframe
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply wp_u64 $$ [$He] as He
  unfold encOwn
  icases He with ⟨%sl, He, Hsl, Hcap⟩
  try wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hb] as %sl' ⟨Hsl, Hcap, Hb⟩
  have hfr : [] ++ encU64 b.len ++ bs = frame bs := by
    rw [← w64_len_of_slice b bs Hlen]; rfl
  rw [hfr]
  try wp_auto
  ihave #Hci := sendTok_connIs $$ Htok
  wp_apply (wp_Now _) $$ [$Hmclk] as %tm -
  wp_apply wp_Add as %tm' -
  wp_apply wp_SetWriteDeadline t cn s a la ra tm' (fun _ => iprop(True)) $$ [] as %err0 -
  · iframe Hc
    imod deadline_w_au cn s _ $$ Hci with ⟨%st, Hst, Hk⟩
    imodintro
    iexists st
    iframe Hst
    iintro %res %st' %Hdo Hst'
    imod Hk $$ %res %st' %Hdo Hst' with -
    imodintro
    itrivial
  try wp_auto
  wp_apply wp_Write t cn s a la ra sl' (frame bs) (DFrac.own 1) ed (writeP cn s P W) $$ [Hsl Htok]
    as %n %err ⟨%w2, %res, Htok, Hsl, %Hw2, #HE⟩
  · (try iframe Hpoll); iframe Hc Hsl Hed
    isplitl [Htok]
    · iapply writeP_init $$ Htok
    · iapply write_acc cn s P W (frame bs); iexact HP
  icases net.resErr_netErr _ _ _ _ _ _ _ $$ HE with %Hne
  unfold writeP
  obtain ⟨hw2, -, hnone, -⟩ := Hw2
  cases res with
  | some k =>
    obtain ⟨pe, rfl⟩ := Hne.2 (by simp)
    try wp_auto
    iapply HΦ
    iexists w2
    iframe
    ipureintro
    exact ⟨hw2, fun h => by cases h⟩
  | none =>
    have herr := Hne.1 rfl
    subst herr
    try wp_auto
    iapply HΦ
    iexists w2
    iframe
    ipureintro
    exact ⟨hw2, fun _ => hnone rfl⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
