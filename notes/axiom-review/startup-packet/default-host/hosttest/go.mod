module hosttest

go 1.27

require (
	go.etcd.io/etcd/client/pkg/v3 v3.8.0-alpha.0
	go.etcd.io/etcd/pkg/v3 v3.6.0
)

require (
	go.uber.org/multierr v1.11.0 // indirect
	go.uber.org/zap v1.28.0 // indirect
	golang.org/x/sys v0.48.0 // indirect
)

replace go.etcd.io/etcd/pkg/v3 => /shared/etcd-grove/.lake/go-src/etcd/pkg

replace go.etcd.io/etcd/client/pkg/v3 => /shared/etcd-grove/.lake/go-src/etcd/client/pkg
