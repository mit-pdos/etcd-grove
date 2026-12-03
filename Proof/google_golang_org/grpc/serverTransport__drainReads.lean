/-
The proof of `grpc.serverTransport.drainReads`
(`Spec/google_golang_org/grpc/serverTransport__drainReads.lean`): each `Read` into the local array
`b[:]` goes through `read_au`, extending the reader's token; the loop stops at an error.
-/
module

public import Spec.google_golang_org.grpc.serverTransport__drainReads
public import Net.Spec.net.Conn__Read
public import Proof.encoding.base64.Lemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions] [net_sem : net.Assumptions]

theorem grpc.serverTransport.drainReads.wp_proof
    (wp_Read : net.Conn.Read.spec (GF := GF) (hG := hG)) :
    grpc.serverTransport.drainReads.spec (GF := GF) (hG := hG) := by
  intro t Svc Ps Pc sc γ R
  wp_start as ⟨#Ht, Htok⟩
  iunfold srvTransIs at Ht
  icases Ht with ⟨%dch, %γd, #Hconn, #Hca, -⟩
  ihave #Hpoll := _root_.Perennial.net.connAt_poll _ _ _ _ _ _ $$ Hca
  ihave #Hio := _root_.Perennial.net.connAt_io _ _ _ _ _ _ $$ Hca
  ihave ⟨%edl, #Hed⟩ := internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll
  ihave #HEOF := io.eof_of_init $$ Hio
  unfold errors.newVar
  icases HEOF with ⟨%xe, #Hxe, -⟩
  wp_auto
  ihave HI : (∃ (a : GoArray w8 4096) (R' : List w8), "b" ∷ b_ptr ↦ a ∗
      "Htok" ∷ recvTokL (Gg := hG.goose_globalGS) sc.cn true Pc (R ++ R') : IProp GF) $$ [b Htok]
  · iexists zero_val (GoArray w8 4096), []
    rw [List.append_nil]
    iframe b Htok
  wp_for HI
  (try wp_auto)
  ihave Hsl := base64.array_slice0 b_ptr 4096 a (by decide) $$ b
  wp_apply wp_Read sc.c sc.cn true sc.a sc.la sc.ra _ a.arr
      (interface.mkOk errors.errorString.ty.PointerType #xe)
      (interface.mkOk internal.poll.DeadlineExceededError.ty.PointerType #edl)
      (fun r => recvTokL (Gg := hG.goose_globalGS) sc.cn true Pc (R ++ R' ++ r.got))
      $$ [Hsl Htok] as %k %err ⟨%r, %bs', Htok, Hsl, %Hout, HE⟩
  · iframe Hsl
    iframe #
    imod read_au (Gg := hG.goose_globalGS) sc.cn true Pc (R ++ R') _ $$ Htok
      with ⟨%st, %d, HEn, HD, Hk⟩
    imodintro
    iexists st, d
    iframe HEn HD
    iintro %r %d' %Hro HEn HD
    imod Hk $$ %r %d' %Hro HEn HD with ⟨Htok, -⟩
    imodintro
    iexact Htok
  ihave Hb := base64.slice0_array b_ptr 4096 bs' ⟨by decide, by decide⟩ $$ Hsl
  cases r with
  | bytes bs =>
    simp only [_root_.Perennial.net.ReadErr]
    icases HE with %Herr
    subst Herr
    wp_auto
    wp_for_post
    rw [show ReadRes.got (.bytes bs) = bs from rfl]
    iframe HΦ t
    iexists _, R' ++ bs
    rw [← List.append_assoc]
    iframe Hb Htok
  | eof =>
    simp only [_root_.Perennial.net.ReadErr]
    icases HE with %Herr
    subst Herr
    wp_auto
    wp_for_post
    iapply HΦ
    iexists R'
    rw [show ReadRes.got .eof = [] from rfl, List.append_nil]
    iexact Htok
  | err e =>
    simp only [_root_.Perennial.net.ReadErr]
    icases _root_.Perennial.net.resErr_netErr _ _ _ _ _ _ _ $$ HE with %Hne
    obtain ⟨pe, rfl⟩ := Hne.2 (by simp)
    wp_auto
    wp_for_post
    iapply HΦ
    iexists R'
    rw [show ReadRes.got (.err e) = [] from rfl, List.append_nil]
    iexact Htok

end proof

end EtcdGrove
end Perennial
