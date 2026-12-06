/-
Lean-first (no Rocq counterpart).

The proof of `roundTrip`: the request appended to the conversation's requests (`k.reqs`), its frame
allowed by `reqP` (the answers read so far, `convC`'s lower bound of `k.anss`, as many as the requests
before it); `send`, then `recv` (a failure of either gives the connection up, `convDead`). The
frame read is the server's next answer: `ansP`'s fact of what was read (its slot the conversation's,
`depSlotOf_agree`; its answers comparable with those read, `mono_list_lb_valid`), parsed by
`ans_parse` (the answers' bodies shorter than `2 ^ 63`, so a frame's header determines its body).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.roundTrip
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.send
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.recv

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
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem roundTrip.wp_proof (wp_send : send.spec (GF := GF) (hG := hG))
    (wp_recv : recv.spec (GF := GF) (hG := hG)) :
    roundTrip.spec (GF := GF) (hG := hG) := by
  intro c k rs ans r b dq Hok
  wp_start as ⟨Hc, Hb, #Hca⟩
  unfold convC
  icases Hc with ⟨%cn, %a, %γs, %rb, #Hconn, #Hslot, Hreqs, %Hrok, #Hasked, Hend, Hrdl, %Hlen,
    #Hanslb, #Hansok, ⟨%Hbnd, %HbA⟩⟩
  ihave %Hbl := ownSlice_len $$ Hb
  have hr63 : (encReq r).length < 2 ^ 63 := by
    rw [Hbl.1]; have := Hbl.2; word
  have Hbnd' : ∀ x ∈ rs ++ [r], (encReq x).length < 2 ^ 63 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact Hbnd x hx
    · rw [List.mem_singleton.1 hx]; exact hr63
  unfold connEnd
  icases Hend with ⟨Hsend, Hrecv⟩
  ihave HrL := recvTok_L $$ Hrecv
  icases recvTokL_sentLb (Gg := hG.goose_globalGS) cn false _ _ $$ HrL with ⟨HrL, #HsA⟩
  iapply fupd_wp
  imod monoListAuthOwn_update_app [r] $$ Hreqs with ⟨Hreqs, #Hrlb⟩
  imodintro
  ihave #HP : (□ reqP (GF := GF) cn (frames (rs.map encReq) ++ frame (encReq r))) $$ []
  · imodintro
    unfold reqP
    iexists γs, k, rs ++ [r]
    iframe Hslot Hrlb Hca
    isplitr
    · ipureintro
      exact ⟨by rw [List.map_append, List.map_singleton, frames_snoc], Hok⟩
    isplitr
    · iexists ans
      isplitr
      · simp only [Bool.not_false]; iexact HsA
      ipureintro
      exact ⟨by simp [Hlen], HbA⟩
    ipureintro; exact Hbnd'
  try wp_auto
  wp_apply wp_send c cn false a reqP (frames (rs.map encReq)) b (encReq r) dq $$ [Hb Hsend]
    as %okS ⟨%w, Hb, Hsend, %Hw⟩
  · iframe Hconn Hb Hsend HP
  cases okS with
  | false =>
    try wp_auto
    iapply HΦ
    iframe Hb
    iright
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    unfold convDead
    iexists cn, a
    iframe Hconn
    iapply sendTok_connIs $$ Hsend
  | true =>
  have hw : w = frame (encReq r) := Hw.2 rfl
  subst hw
  wp_auto_lc 1
  iapply wp_fupd
  wp_apply wp_recv c cn false a ansP (frames (ans.map encAns)) rb $$ [HrL Hrdl]
    as %dv %okR ⟨%got, %rb', HrL, Hrdl, %Hdv, Hres⟩
  · iframe Hconn HrL Hrdl
  icases Hres with (⟨%Hf, Hnil⟩ | ⟨%bd, ⟨%Hokt, %Hgot, %Hbd⟩, Hbd⟩)
  · subst Hf
    try wp_auto
    imodintro
    iapply HΦ
    iframe Hb
    iright
    isplitr
    · ipureintro; exact ⟨rfl, Hdv⟩
    iframe Hnil
    unfold convDead
    iexists cn, a
    iframe Hconn
    iapply sendTok_connIs $$ Hsend
  subst Hokt Hgot
  ihave HrT := recvTokL_later (Gg := hG.goose_globalGS) cn false _ _ $$ HrL
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HrT with HrT
  icases recvTok_proto (Gg := hG.goose_globalGS) cn false _ _ $$ HrT with ⟨HrT, #Hpp⟩
  unfold protoPrefix
  icases Hpp with (%Hnil | ⟨%ext, %Hext, #HA⟩)
  · exfalso
    have := congrArg List.length Hnil
    simp [frame_length'] at this
  unfold ansP
  icases HA with ⟨%γs', %k', %ans', #Hof', #Hlb', ⟨%Hext', %Hbnd2⟩, #Hoks'⟩
  ihave #Hslot2 := Hslot
  unfold convSlot
  icases Hslot2 with ⟨#Hof, -⟩
  icases depSlotOf_agree (Gg := hG.goose_globalGS) cn γs γs' k k' $$ Hof Hof' with %Hag
  obtain ⟨rfl, rfl⟩ := Hag
  icases mono_list_lb_valid k.anss ans ans' $$ Hanslb Hlb' with %Hcmp
  subst Hext'
  obtain ⟨x, hx, hbdx, hpre⟩ := ans_parse Hcmp (by have h26 : bd.length ≤ 2 ^ 26 := Hbd; omega) Hbnd2 Hext
  subst hbdx
  ihave #Hx := BigSepL.bigSepL_lookup (Φ := fun i y => ansOk (GF := GF) k i y) hx $$ Hoks'
  try wp_auto
  imodintro
  iapply HΦ
  iframe Hb
  ileft
  isplitr
  · ipureintro; exact ⟨rfl, Hdv⟩
  iexists x
  iframe Hbd
  rw [← Hlen]
  iframe Hx
  iexists cn, a, γs, rb'
  iframe Hconn Hslot Hreqs Hrdl Hca
  rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton, frames_snoc, frames_snoc]
  iframe Hsend HrT
  isplitr
  · ipureintro; exact Hok
  isplitr
  · ipureintro; simp [Hlen]
  isplitr
  · iapply monoListLbOwn_le _ hpre $$ Hlb'
  isplitl
  · iapply BigSepL.bigSepL_snoc.2
    iframe Hansok Hx
  ipureintro
  refine ⟨Hbnd', fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact HbA y hy
  · rw [List.mem_singleton.1 hy]
    exact Hbnd2 _ (List.mem_of_getElem? hx)

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
