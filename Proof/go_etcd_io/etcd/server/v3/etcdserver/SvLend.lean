/-
**What the storage-version monitor's goroutine lends for a use of the backend** (#102 item 11 stage 2, 2026-12-22): a
reader's token of the server's current backend, and its shared contract, for the time the caller holds `s.bemu`'s read lock.
A definition file: the server's `StorageVersion` and the adapter's `UpdateStorageVersion` take it. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`Tok` lends a reader's token of the current backend** (persistent). Whoever holds `s.bemu`'s read lock has a share of
`γbe`, which names the current backend `d` (`bemuP`); for that share, `Tok` and a later credit it gets a backend `d'` with the
same names and location, its contract (`srvWTBk`) and a reader's token (`bkRT`: a reader slot and a share of the backend
open, so `Cleanup` has not closed it), and gives the token back for the share and `Tok`. -/
def srvBkLend (γbe : GName) (Tok : IProp GF) : IProp GF :=
  iprop(□ ∀ d : mvcc.KBReal, Tok -∗ £ 1 -∗ dghostVar γbe (DFrac.own sync.rfrac.half.half) (bkKey d) ={⊤}=∗
    ∃ d' : mvcc.KBReal, ⌜bkKey d = bkKey d'⌝ ∗ srvWTBk d' ∗ apply.bkRT d' ∗
      (apply.bkRT d' ={⊤}=∗ Tok ∗ dghostVar γbe (DFrac.own sync.rfrac.half.half) (bkKey d)))

instance srvBkLend_persistent (γbe : GName) (Tok : IProp GF) : Persistent (srvBkLend γbe Tok) := by
  unfold srvBkLend; infer_instance

/-- **What the storage version monitor's goroutine holds between its sessions**: its half of the session's state in the write budget's
pool, and its running receipt, at the name `r`. -/
def srvMonTok (γp : WTNames) (r : GName) : IProp GF := iprop(srvWTMon γp ∗ ownToks r 1)

set_option linter.unusedVariables false in
/-- **The monitor lends the pool's reader token** (`srvWTPool`): a session checks it out, leaving half of the lock's share of `γbe` and the receipt,
and its half of the state says so until it returns the token, so the pool then still has both. -/
theorem srvBkLend_of_pool (E : apply.AEnv GF) (γp : WTNames) (r : GName) :
    srvWTPool (GF := GF) E γp ∗ dghostVar γp.reg DFrac.discard (some r) ⊢ srvBkLend E.γbe (srvMonTok γp r) := by
  iintro ⟨#Hp, #Hreg⟩
  iunfold srvBkLend
  iintro !> %d HT Hlc Hg
  iunfold srvMonTok at HT
  icases HT with ⟨Hm, Hr⟩
  iunfold srvWTMon at Hm
  unfold srvWTPool
  iinv Hp with ⟨%a, %d0, >Ha, >Hg0, ⟨#Hs0, #Hbk⟩, >Hc, Hrt⟩ Hclose
  ihave %Hk := dghostVar_agree E.γbe (bkKey d) _ (bkKey d0) _ $$ Hg Hg0
  icombine Hbk Hrt as Hx
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvWTN) $$ Hlc Hx with ⟨#Hbk0, Hrt⟩
  icases Hrt with (⟨Hrt, Hmi⟩ | ⟨%q, Hq, %r', #Hreg', Hrun⟩)
  · -- the token in
    imod srvWTMon_set γp none (some sync.rfrac.half.half.half) $$ [$Hm $Hmi] with ⟨Hm, Hmi⟩
    -- half of the lock's share is left in the pool; the rest names the backend at the token's return
    icases (dghostVar_split (GF := GF) E.γbe (bkKey d) (DFrac.own sync.rfrac.half.half.half)
        (DFrac.own sync.rfrac.half.half.half)) $$ [Hg] with ⟨Hg, Hgk⟩
    · rw [DFrac.op_own, Qp.half_add_half]; iexact Hg
    imod Hclose $$ [Ha Hg Hg0 Hc Hr Hmi] with -
    · inext
      iexists a, d0
      iframe Ha Hg0 Hs0 Hbk Hc
      iright
      iexists sync.rfrac.half.half.half
      rw [← Hk]
      iframe Hg
      iexists r
      iframe Hreg
      ileft; iframe Hr Hmi
    imodintro
    iexists d0
    iframe Hrt Hbk0
    isplitr
    · ipureintro; exact Hk
    -- the token back
    iintro Hrt
    iinv Hp with ⟨%a1, %d1, >Ha, >Hg0, ⟨#Hs1, -⟩, >Hc, Hrt1⟩ Hclose
    icases Hrt1 with (⟨-, >Hmi⟩ | > ⟨%q, Hq, %r', #Hreg', Hrun⟩)
    · iexfalso
      ihave %Hf := dghostVar_agree γp.mon _ _ _ _ $$ Hm Hmi
      cases Hf
    ihave %Hr := dghostVar_agree γp.reg _ _ _ _ $$ Hreg Hreg'
    obtain rfl := Option.some.inj Hr
    icases Hrun with (⟨Hr, Hmi⟩ | ⟨-, Hmi⟩)
    · ihave %Hqq := dghostVar_agree γp.mon _ _ _ _ $$ Hm Hmi
      obtain rfl := Option.some.inj Hqq
      ihave %Hk1 := dghostVar_agree E.γbe (bkKey d) _ (bkKey d1) _ $$ Hgk Hg0
      have hst : srvWTStockInv (GF := GF) γp.cnt d1 = srvWTStockInv γp.cnt d0 := by
        have h : d1.γB = d0.γB := congrArg Prod.fst (Hk1.symm.trans Hk)
        unfold srvWTStockInv; rw [h]
      imod srvWTMon_set γp _ none $$ [$Hm $Hmi] with ⟨Hm, Hmi⟩
      rw [hst, ← Hk1]
      ihave Hg : dghostVar E.γbe (DFrac.own sync.rfrac.half.half) (bkKey d) $$ [Hq Hgk]
      · have h := (dghostVar_fractional (GF := GF) E.γbe (bkKey d)).fractional sync.rfrac.half.half.half
          sync.rfrac.half.half.half
        rw [Qp.half_add_half] at h
        iapply h.2
        iframe
      imod Hclose $$ [Ha Hg0 Hc Hrt Hmi] with -
      · inext
        iexists a1, d0
        rw [← Hk]
        iframe Ha Hg0 Hs1 Hbk0 Hc
        ileft; iframe Hrt Hmi
      imodintro
      iunfold srvMonTok; iunfold srvWTMon
      iframe Hm Hr Hg
    · iexfalso
      ihave %Hf := dghostVar_agree γp.mon _ _ _ _ $$ Hm Hmi
      cases Hf
  · iexfalso
    ihave %Hr := dghostVar_agree γp.reg _ _ _ _ $$ Hreg Hreg'
    obtain rfl := Option.some.inj Hr
    icases Hrun with (⟨-, Hmi⟩ | ⟨Hw, -⟩)
    · ihave %Hf := dghostVar_agree γp.mon _ _ _ _ $$ Hm Hmi
      cases Hf
    · icombine Hw Hr gives %Hle
      omega

end defs

end EtcdGrove
end Perennial
