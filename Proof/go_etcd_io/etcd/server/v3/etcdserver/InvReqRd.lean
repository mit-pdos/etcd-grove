/-
**The requests' readers of the store and the backend** (#102 item 6, 2026-12-27; Go: `server/etcdserver/drain.go`).
Lean-first (no Rocq counterpart).

A request handler reads the store and the backend with a reader token of the store and a share of the server's live
flag (`srvReqRd`), which the server's `Cleanup` needs back before it closes the backend. A handler cannot own them
outright: it may still run when the server stops. So each is lent (`GoAttachLoan.lean`), against evidence that the
borrower is done, or that there is no stop, by the time `run` collects them after `s.wg.Wait()`:

* a goroutine `GoAttach` started, for its receipt (`goPending`);
* an HTTP handler, for the receipt of its `attach` (`goAttached`): the server waits for its `Done`;
* anyone, on a server that is never stopped (`goNeverStops`): gRPC's handlers. The server's stop does not wait for them
  itself (the embedder stops gRPC first), so a member that serves gRPC takes these loans only once the right to stop it
  is given up; nothing is assumed of grpc's `Stop`.

`srvReqRdStock` is all of it: `NewServer` keeps it for the stop, `start` lends it (`srvReqRd_lend`: the tickets, one for
each request thread, and what `run` keeps, `srvReqRdOwed`), and `run` has it
whole again after `Wait` (`srvReqRd_collect`), for `Cleanup`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Code.go_etcd_io.etcd.server.v3.etcdserver
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvStop
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Write
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GoAttachLoan
public import Perennial.Proof.sync.Results
public import Proof.errors.StorageError

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- The copies in each of the revocation's pools: one fewer than the server's thread bound's limit
(`threadBound GF ≤ backend.rdPoolN`, `isServerBuilt`'s `%Hbound`), what `threadPool.initL` needs. -/
@[word_unfold] def srvRevokePoolN : Nat := backend.rdPoolN - 1

/-- **The requests' readers**: one for each request thread (`srvRunPool`'s), and one more, the token until then the
compactor's, which nobody takes. (The storage-version monitor needs none: it reads with the write budget's token of the
backend, `srvWTPool`.) -/
@[word_unfold] def srvReqRdN : Nat := srvRevokePoolN + 1

theorem srvReqRdN_pos : 0 < srvReqRdN := by
  unfold srvReqRdN srvRevokePoolN backend.rdPoolN; omega

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `n` of `M ≥ n` copies of `P`. -/
theorem replicate_takeN (P : IProp GF) (n M : Nat) (h : n ≤ M) :
    ([∗list] _x ∈ List.replicate M (), P) ⊢
      ([∗list] _x ∈ List.replicate n (), P) ∗ [∗list] _x ∈ List.replicate (M - n) (), P := by
  obtain ⟨m, rfl⟩ : ∃ m, M = n + m := ⟨M - n, by omega⟩
  rw [← List.replicate_append_replicate, Nat.add_sub_cancel_left]
  iintro H
  icases BigSepL.bigSepL_append.1 $$ H with ⟨H1, H2⟩
  iframe H1 H2

/-- Each of `n` copies of `P` gives `Q`. -/
theorem replicate_mono (P Q : IProp GF) (n : Nat) (h : P ⊢ Q) :
    ([∗list] _x ∈ List.replicate n (), P) ⊢ [∗list] _x ∈ List.replicate n (), Q := by
  induction n with
  | zero => iintro -; rw [List.replicate_zero]; iapply BigSepL.bigSepL_nil.2; itrivial
  | succ n ih =>
    rw [List.replicate_succ]
    iintro HP
    icases BigSepL.bigSepL_cons.1 $$ HP with ⟨HP1, HP⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [HP1]
    · iapply h $$ HP1
    · iapply ih $$ HP

/-- `n` copies of `P` and `n` of `Q` are `n` of `P ∗ Q` (as `InvBoot`'s `replicate_sep`). -/
theorem replicate_pair (P Q : IProp GF) (n : Nat) :
    ([∗list] _x ∈ List.replicate n (), P) ∗ ([∗list] _x ∈ List.replicate n (), Q) ⊢
      [∗list] _x ∈ List.replicate n (), iprop(P ∗ Q) :=
  BigSepL.bigSepL_sep_eqv.2

/-- Division into the unit-indexed slots used by the server pools. -/
theorem replicate_fractional (P : Qp → IProp GF) [Fractional P] (q : Qp) (n : Nat) (hn : 0 < n) :
    P q ⊢ [∗list] _x ∈ List.replicate n (), P (q.divide_even n hn) := by
  cases n with
  | zero => omega
  | succ k =>
    have h := fractional_divide_equal (Φ := P) q k
    let r := q.divide_even (k + 1) hn
    have hm : List.replicate (k + 1) r = (List.replicate (k + 1) ()).map (fun _ => r) := by
      rw [List.map_replicate]
    rw [hm, BigSepL.bigSepL_map] at h
    exact h

/-- Share of the live flag per request reader: half of the flag over the readers. The other half is the stop's. -/
def lvPoolShare : Qp := Qp.divide_even (1 : Qp).half srvReqRdN srvReqRdN_pos

theorem dgFalse_split (γ : GName) (q1 q2 : Qp) :
    dghostVar (GF := GF) γ (DFrac.own (q1 + q2)) false ⊣⊢
      dghostVar γ (DFrac.own q1) false ∗ dghostVar γ (DFrac.own q2) false := by
  constructor
  · have h := dghostVar_split (GF := GF) γ false (DFrac.own q1) (DFrac.own q2)
    rw [DFrac.op_own] at h
    exact wand_entails h
  · iintro ⟨H1, H2⟩
    icombine H1 H2 as H
    iexact H

/-- `n + 1` copies of a share join. -/
theorem replicate_join (P : Qp → IProp GF) [Fractional P] (r : Qp) : ∀ (n : Nat) (q : Qp),
    q.val = ((n : Rat) + 1) * r.val → ([∗list] _x ∈ List.replicate (n + 1) (), P r) ⊢ P q
  | 0, q, h => by
    have hq : q = r := Subtype.ext (by rw [h]; grind)
    subst hq
    rw [show List.replicate (0 + 1) () = [()] from rfl]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H, -⟩
    iexact H
  | n + 1, q, h => by
    have hr := r.property
    have hpos : (0 : Rat) < ((n : Rat) + 1) * r.val :=
      Rat.mul_pos (by have : (0 : Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n
                      grind) hr
    have hq : q = r + ⟨((n : Rat) + 1) * r.val, hpos⟩ := Subtype.ext (by
      show q.val = r.val + ((n : Rat) + 1) * r.val
      rw [h]; push_cast; grind)
    rw [hq, List.replicate_succ]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    iapply (Fractional.fractional (Φ := P) r _).2
    iframe H1
    iapply replicate_join P r n _ rfl $$ H

/-- `replicate_fractional`'s converse. -/
theorem replicate_fractional_join (P : Qp → IProp GF) [Fractional P] (q : Qp) (n : Nat) (hn : 0 < n) :
    ([∗list] _x ∈ List.replicate n (), P (q.divide_even n hn)) ⊢ P q := by
  cases n with
  | zero => omega
  | succ k =>
    refine replicate_join P _ k q ?_
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    have : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
    rw [Qp.val_divide_even, hcast, Rat.mul_div_cancel_left _]
    grind

/-- `n` reader tokens of the store, one by one. -/
theorem readers_singles (γ : mvcc.api.MvccName) (hS : mvcc.api.mvccReaders_split.law (GF := GF) (hG := hG)) :
    ∀ n : Nat, mvcc.api.mvccReaders (GF := GF) γ n ⊢ [∗list] _x ∈ List.replicate n (), mvcc.api.mvccReaders γ 1
  | 0 => by iintro -; rw [List.replicate_zero]; iapply BigSepL.bigSepL_nil.2; itrivial
  | n + 1 => by
    rw [List.replicate_succ]
    iintro H
    icases (hS γ n 1).1 $$ H with ⟨H, H1⟩
    iapply BigSepL.bigSepL_cons.2
    iframe H1
    iapply readers_singles γ hS n $$ H

/-- They join. -/
theorem readers_join (γ : mvcc.api.MvccName) (hS : mvcc.api.mvccReaders_split.law (GF := GF) (hG := hG)) :
    ∀ n : Nat, ([∗list] _x ∈ List.replicate (n + 1) (), mvcc.api.mvccReaders (GF := GF) γ 1) ⊢ mvcc.api.mvccReaders γ (n + 1)
  | 0 => by
    rw [show List.replicate (0 + 1) () = [()] from rfl]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H, -⟩
    iexact H
  | n + 1 => by
    rw [List.replicate_succ]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    iapply (hS γ (n + 1) 1).2
    iframe H1
    iapply readers_join γ hS n $$ H

end lemmas

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **What a request reads the store and the backend with**: a reader token of the store `γ` (none is out when the
backend closes) and a share of the server's live flag `γlv` at `false` (`bemuP`'s backend is open). -/
def srvReqRd (γ : mvcc.api.MvccName) (γlv : GName) : IProp GF :=
  iprop(mvcc.api.mvccReaders γ 1 ∗ dghostVar γlv (DFrac.own lvPoolShare) false)

/-- **All the requests' readers**, and the serving half of the live flag. -/
def srvReqRdStock (γ : mvcc.api.MvccName) (γlv : GName) : IProp GF :=
  iprop(mvcc.api.mvccReaders γ srvReqRdN ∗ dghostVar γlv (DFrac.own (1 : Qp).half) false)

/-- **The right to borrow one request reader** (`goLoan_takeK`), at the server's names `γg`. -/
abbrev srvReqRdTicket (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName) : IProp GF :=
  goLoanTicket γg (srvReqRd γ γlv)

/-- **What `run` keeps for the readers lent**: all of them come back once `s.wg.Wait()` returned. -/
def srvReqRdOwed (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate srvReqRdN (), goLoanOwed γg (srvReqRd γ γlv))

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `n` copies of `R` lent. -/
theorem goLoan_allocN (γg : GoNames) (R : IProp GF) (Em : CoPset) : ∀ n : Nat,
    ([∗list] _x ∈ List.replicate n (), R) ⊢ |={Em}=>
      ([∗list] _x ∈ List.replicate n (), goLoanTicket γg R) ∗ [∗list] _x ∈ List.replicate n (), goLoanOwed γg R
  | 0 => by
    simp only [List.replicate_zero]
    iintro -
    imodintro
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; itrivial
    · iapply BigSepL.bigSepL_nil.2; itrivial
  | n + 1 => by
    rw [List.replicate_succ]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    imod goLoan_alloc γg R Em $$ H1 with ⟨Ht, Ho⟩
    imod goLoan_allocN γg R Em n $$ H with ⟨Hts, Hos⟩
    imodintro
    isplitl [Ht Hts]
    · iapply BigSepL.bigSepL_cons.2; iframe Ht Hts
    · iapply BigSepL.bigSepL_cons.2; iframe Ho Hos

/-- `n` copies of `R` back, once `Wait` returned. -/
theorem goLoan_reclaimN (γg : GoNames) (R : IProp GF) : ∀ n : Nat,
    ([∗list] _x ∈ List.replicate n (), goLoanOwed γg R) ∗ goNoPending γg ⊢ |={⊤}=>
      ▷ [∗list] _x ∈ List.replicate n (), R
  | 0 => by
    simp only [List.replicate_zero]
    iintro -
    imodintro
    inext
    iapply BigSepL.bigSepL_nil.2; itrivial
  | n + 1 => by
    rw [List.replicate_succ]
    iintro ⟨H, #Hn⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    imod goLoan_reclaim γg R $$ [H1] with H1
    · iframe H1 Hn
    imod goLoan_reclaimN γg R n $$ [H] with H
    · iframe H Hn
    imodintro
    inext
    iapply BigSepL.bigSepL_cons.2
    iframe H1 H

/-- **On a server that never stops** (`goNeverStops`: its stop right was given up), a request reader for good: nothing
collects it. -/
theorem srvReqRd_never (hT : ∀ γ n, Timeless (mvcc.api.mvccReaders (GF := GF) γ n)) 
    (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName) :
    srvReqRdTicket γg γ γlv ∗ goNeverStops γg ⊢ |={⊤}=> srvReqRd (GF := GF) γ γlv := by
  have := hT γ 1
  have : Timeless (srvReqRd (GF := GF) γ γlv) := by unfold srvReqRd; infer_instance
  iintro ⟨Ht, #Hn⟩
  imod goLoan_takeK γg .never (srvReqRd γ γlv) $$ [Ht] with ⟨>HR, -⟩
  · simp only [goLoanHolder]; iframe Ht Hn
  imodintro; iexact HR

/-- `n` of them. -/
theorem srvReqRd_neverN (hT : ∀ γ n, Timeless (mvcc.api.mvccReaders (GF := GF) γ n)) 
    (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName) : ∀ n : Nat,
    ([∗list] _x ∈ List.replicate n (), srvReqRdTicket γg γ γlv) ∗ goNeverStops γg ⊢ |={⊤}=>
      [∗list] _x ∈ List.replicate n (), srvReqRd (GF := GF) γ γlv
  | 0 => by
    simp only [List.replicate_zero]
    iintro -
    imodintro
    iapply BigSepL.bigSepL_nil.2; itrivial
  | n + 1 => by
    rw [List.replicate_succ]
    iintro ⟨H, #Hn⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    imod srvReqRd_never hT γg γ γlv $$ [H1] with H1
    · iframe H1 Hn
    imod srvReqRd_neverN hT γg γ γlv n $$ [H] with H
    · iframe H Hn
    imodintro
    iapply BigSepL.bigSepL_cons.2; iframe H1 H

/-- **The right to read the store and the backend while attached** (#102 item 6, 2026-12-27), in either kind of member
(`nv`): one that never stops (`goNeverStops`) has a request reader for good; one that may stop has a ticket, good for a
reader while its handler is attached (`srvStoreRight_take`). -/
def srvStoreRight (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName) (nv : Bool) : IProp GF :=
  if nv then iprop(goNeverStops γg ∗ srvReqRd γ γlv) else srvReqRdTicket γg γ γlv

/-- **An attached handler's request reader**, until it detaches. -/
theorem srvStoreRight_take (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName) (nv : Bool) :
    srvStoreRight (GF := GF) γg γ γlv nv ∗ goAttached γg ⊢ |={⊤}=> ▷ srvReqRd γ γlv ∗
      (▷ srvReqRd γ γlv ={⊤}=∗ ▷ srvStoreRight γg γ γlv nv ∗ goAttached γg) := by
  cases nv
  · simp only [srvStoreRight, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Ht, Ha⟩
    imod goLoan_takeK γg .attached (srvReqRd γ γlv) $$ [Ht Ha] with ⟨HR, Hout⟩
    · simp only [goLoanHolder]; iframe Ht Ha
    imodintro
    iframe HR
    iintro HR
    imod goLoan_returnK γg .attached (srvReqRd γ γlv) $$ [Hout HR] with ⟨Ha, Ht⟩
    · iframe Hout HR
    simp only [goLoanHolder]
    imodintro
    iframe Ha
    inext; iexact Ht
  · simp only [srvStoreRight, ↓reduceIte]
    iintro ⟨⟨#Hn, HR⟩, Ha⟩
    imodintro
    iframe HR
    iintro HR
    imodintro
    iframe Ha
    inext; iframe Hn HR

/-- **What a handler attaches with** (`EtcdServer.attach`, and the reads it does then): a reader slot of `wgMu`, its
level-5 token and the right to read. -/
def srvAttachRes (s : Loc) (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName) (nv : Bool) : IProp GF :=
  iprop(srvWgReaderAt s γg ∗ srvStoreRight γg γ γlv nv ∗ levelTok 5)

/-- On a member that never stops, `attach` does not refuse. -/
theorem srvStoreRight_stopped (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName) :
    srvStoreRight (GF := GF) γg γ γlv true ∗ goStopped γg ⊢ False := by
  simp only [srvStoreRight, ↓reduceIte]
  iintro ⟨⟨#Hn, -⟩, #Hs⟩
  iapply goStopped_never γg
  iframe Hs Hn

/-- **The readers lent** (`start`): the tickets, and what `run` keeps. -/
theorem srvReqRd_lend (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName) (Em : CoPset)
    (hS : mvcc.api.mvccReaders_split.law (GF := GF) (hG := hG)) :
    srvReqRdStock γ γlv ⊢ |={Em}=>
      ([∗list] _x ∈ List.replicate srvReqRdN (), srvReqRdTicket (GF := GF) γg γ γlv) ∗ srvReqRdOwed γg γ γlv := by
  iintro H
  iunfold srvReqRdStock at H
  icases H with ⟨Hrds, Hlv⟩
  ihave Hrds := readers_singles γ hS srvReqRdN $$ Hrds
  ihave Hlv := replicate_fractional (fun q => dghostVar (GF := GF) γlv (DFrac.own q) false) (1 : Qp).half
    srvReqRdN srvReqRdN_pos $$ Hlv
  ihave HR := replicate_pair _ _ srvReqRdN $$ [Hrds Hlv]
  · iframe Hrds Hlv
  imod goLoan_allocN γg (srvReqRd γ γlv) Em srvReqRdN $$ [HR] with ⟨Ht, Ho⟩
  · iunfold srvReqRd; iExactEq HR; rfl
  imodintro
  iunfold srvReqRdOwed
  iframe Ht Ho

/-- **The readers collected** (`run`, after `s.wg.Wait()`): no borrower is left, and the server is stopped, so all of
them are back. -/
theorem srvReqRd_collect (γg : GoNames) (γ : mvcc.api.MvccName) (γlv : GName)
    (hS : mvcc.api.mvccReaders_split.law (GF := GF) (hG := hG)) :
    srvReqRdOwed (GF := GF) γg γ γlv ∗ goNoPending γg ⊢ |={⊤}=> ▷ srvReqRdStock γ γlv := by
  iintro ⟨H, #Hn⟩
  iunfold srvReqRdOwed at H
  imod goLoan_reclaimN γg (srvReqRd γ γlv) srvReqRdN $$ [H] with HR
  · iframe H Hn
  imodintro
  inext
  iunfold srvReqRdStock
  ihave HR : iprop([∗list] _x ∈ List.replicate srvReqRdN (),
      iprop(mvcc.api.mvccReaders γ 1 ∗ dghostVar γlv (DFrac.own lvPoolShare) false)) $$ [HR]
  · iunfold srvReqRd at HR; iexact HR
  icases (BigSepL.bigSepL_sep_eqv).1 $$ HR with ⟨H1, H2⟩
  isplitl [H1]
  · have hN : srvReqRdN = (srvReqRdN - 1) + 1 := by have := srvReqRdN_pos; omega
    rw [hN]; iapply readers_join γ hS _ $$ H1
  · have hj := replicate_fractional_join (fun q => dghostVar (GF := GF) γlv (DFrac.own q) false)
      (1 : Qp).half srvReqRdN srvReqRdN_pos
    iapply hj
    iExactEq H2; rfl

end laws

end EtcdGrove
end Perennial
