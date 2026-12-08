/-
Lean-first (no Rocq counterpart).

The proof of `recv`: the read deadline set (`deadline_au`, with the end's `rdlTok`), then `readFull`
of the 8-byte header (an array), its length decoded (`dec.u64`, exact), refused past `maxFrame`, then
`readFull` of the body; the frame read whole is `frame bd`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.recv
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.readFull
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__u64
public import Net.Spec.net.Conn__SetReadDeadline
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Time__Add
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

theorem recv.wp_proof (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Add : time.Time.Add.spec (GF := GF) (hG := hG))
    (wp_SetReadDeadline : net.Conn.SetReadDeadline.spec (GF := GF) (hG := hG))
    (wp_readFull : readFull.spec (GF := GF) (hG := hG)) (wp_u64 : dec.u64.spec (GF := GF) (hG := hG)) :
    recv.spec (GF := GF) (hG := hG) := by
  intro c cn s a P R rb
  wp_start as ⟨#Hconn, HR, Hrdl⟩
  imod machineClockLb_min with #Hmclk
  ihave #Hc0 : (∃ t la ra, ⌜c = interface.mkOk (go.PointerType net.TCPConn.ty) #t⌝ ∗
      net.connAt (GF := GF) t cn s a la ra) $$ []
  · unfold net.isConn
    icases Hconn with ⟨%t, %la, %ra, %Hct, #Hc⟩
    iexists t, la, ra
    iframe Hc
    ipureintro; exact Hct
  icases Hc0 with ⟨%t, %la, %ra, %Hct, #Hc⟩
  subst Hct
  wp_auto
  wp_apply (wp_Now _) $$ [$Hmclk] as %tm -
  wp_apply wp_Add as %tm' -
  wp_apply wp_SetReadDeadline t cn s a la ra tm'
      (fun _ => iprop(∃ b, rdlTok (Gg := hG.goose_globalGS) cn s b)) $$ [Hrdl]
    as %err0 ⟨%res0, ⟨%rb1, Hrdl⟩, -⟩
  · iframe Hc
    imod deadline_au cn s _ _ rb $$ Hrdl with ⟨%st, Hst, Hk⟩
    imodintro
    iexists st
    iframe Hst
    iintro %res %st' %Hdo Hst'
    imod Hk $$ %res %st' %Hdo Hst' with ⟨-, Hrdl⟩
    imodintro
    iexists st'.rdl
    iexact Hrdl
  try wp_auto
  generalize hz : (zero_val (GoArray w8 8)) = za
  obtain ⟨arr⟩ := za
  ihave %Hal := array_len _ _ _ _ $$ hdr
  ihave Hh := slice_array hdr_ptr 8 (array.mk 8 arr) (by simp only; omega) $$ hdr
  have hsl : slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) hdr_ptr) (W64 8 - W64 0) (W64 8 - W64 0) =
      slice.mk hdr_ptr (W64 8) (W64 8) := by
    rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; rfl
  rw [hsl]
  wp_apply wp_readFull _ cn s a P R _ arr $$ [Hh HR] as %ok1 ⟨%got1, %bs1, HR, Hh, %H1⟩
  · iframe; iexact Hconn
  rcases ok1 with _ | _
  · try wp_auto
    iapply HΦ
    iexists got1, rb1
    iframe
    isplitr
    · ipureintro; rfl
    ileft; isplitr; · ipureintro; rfl
    iapply ownSlice_nil
  obtain ⟨hl1, -, hg1⟩ := H1
  have hg := hg1 rfl
  subst hg
  have h8 : got1.length = 8 := by omega
  try wp_auto
  rw [hsl]
  ihave Hdh : decOwn h_ptr (DFrac.own 1) got1 true $$ [h Hh]
  · unfold decOwn; iexists _; iframe
  wp_apply wp_u64 $$ [$Hdh] as %n ⟨%rest', %ok', Hdh, %Hn⟩
  simp only [show 8 ≤ got1.length by omega, ↓reduceIte] at Hn
  obtain ⟨hn, -, -⟩ := Hn
  try wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ
    iexists got1, rb1
    iframe
    isplitr
    · ipureintro; rfl
    ileft; isplitr; · ipureintro; rfl
    iapply ownSlice_nil
  · obtain ⟨hnle, hn0, hsn⟩ := uint_nat_le_of_not_gt n 67108864 (by decide) Hif
    wp_apply wp_slice_make2 (V := w8) n as %bsl ⟨Hb, Hbcap⟩
    · ipureintro; exact hn0
    try wp_auto
    wp_apply wp_readFull _ cn s a P (R ++ got1) _ _ $$ [Hb HR] as %ok2 ⟨%got2, %bs2, HR, Hb, %H2⟩
    · iframe; iexact Hconn
    rcases ok2 with _ | _
    · try wp_auto
      iapply HΦ
      iexists got1 ++ got2, rb1
      rw [← List.append_assoc]
      iframe
      isplitr
      · ipureintro; rfl
      ileft; isplitr; · ipureintro; rfl
      iapply ownSlice_nil
    · obtain ⟨hl2, -, hg2⟩ := H2
      have hg := hg2 rfl
      subst hg
      have hl2' : got2.length = uint.nat n := by rw [hl2, List.length_replicate, hsn]
      try wp_auto
      iapply HΦ
      iexists got1 ++ got2, rb1
      rw [← List.append_assoc]
      iframe
      isplitr
      · ipureintro; rfl
      iright
      iexists got2
      iframe
      ipureintro
      exact ⟨rfl, recv_frame got1 got2 n h8 hn.symm hl2', by rw [hl2']; exact hnle⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
