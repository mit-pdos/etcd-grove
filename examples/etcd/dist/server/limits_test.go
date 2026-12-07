package server

import (
	"testing"

	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/lib/txnwork"
)

// TestKVLimits: the member's --max-txn-ops is the KV workload's MaxTxnOps (txnwork draws
// transactions up to it and models the refusal above it), and its --max-request-bytes the 1.5 MiB
// txnwork's TestRequestSize keeps every request below.
func TestKVLimits(t *testing.T) {
	cfg := serverConfig(Config{Name: "m"}, zap.NewNop())
	if cfg.MaxTxnOps != txnwork.MaxTxnOps {
		t.Fatalf("--max-txn-ops %d, txnwork.MaxTxnOps %d", cfg.MaxTxnOps, txnwork.MaxTxnOps)
	}
	if cfg.MaxRequestBytes != 1536*1024 {
		t.Fatalf("--max-request-bytes %d, TestRequestSize's bound 1.5 MiB", cfg.MaxRequestBytes)
	}
}
