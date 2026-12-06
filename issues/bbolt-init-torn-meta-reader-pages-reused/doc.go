// Package bolttxid0 holds the test of issues/bbolt-init-torn-meta-reader-pages-reused.md.
//
// go.mod builds it against the fork commit that fixes the bug (upamanyus/bbolt
// goose-lean-init-torn, 8ca0aa7): it passes. To see it fail:
//
//	go test -modfile=go.oldpin.mod .   # the fork before the fix (etcd-grove's pin, 9084601)
//	go test -modfile=go.upstream.mod . # etcd-io/bbolt v1.5.0 (e7a8b2d), the version etcd uses
package bolttxid0
