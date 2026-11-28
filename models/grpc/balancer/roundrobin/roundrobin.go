/*
 *
 * Copyright 2017 gRPC authors.
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 */

// Package roundrobin defines a roundrobin balancer. Roundrobin balancer is
// installed as one of the default balancers in gRPC, users don't need to
// explicitly install this balancer.
//
// MODEL: grpc-go's package keeps its name, its constant `Name` and its `init`, which registers the
// builder under `Name` (so `balancer.Get(roundrobin.Name)` is non-nil, as in grpc-go, once the
// package is initialized); the balancer itself is the model's connection management
// (model_clientconn.go), which runs no balancer, so the builder's `Build`, which only grpc-go's
// balancer machinery calls, panics with a NotModelled value (a program that calls it itself is
// outside the model). Added 2026-11-28 for etcd-io/etcd#22328 (client/v3's leader-aware balancer
// names this package).
package roundrobin

import (
	"google.golang.org/grpc/balancer"
)

// Name is the name of round_robin balancer.
const Name = "round_robin"

func init() {
	balancer.Register(builder{})
}

type builder struct{}

func (bb builder) Name() string {
	return Name
}

// notModelled is the value the model panics with outside its scope (models/README.md).
type notModelled string

// NotModelled marks the value as the models' panic.
func (notModelled) NotModelled() {}

// MODEL: grpc-go builds an endpointsharding balancer over pickfirst children; the model runs no
// balancer.
func (bb builder) Build(cc balancer.ClientConn, opts balancer.BuildOptions) balancer.Balancer {
	panic(notModelled("grpc model: the round_robin balancer is not modelled"))
}
