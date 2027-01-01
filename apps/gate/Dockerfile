# The gate as a container: one program without anything beside it but its rules. Build it from the root of the repository:
#   docker build -f apps/gate/Dockerfile -t streamlog-gate .
FROM rust:1.85-alpine AS build
WORKDIR /src
COPY . .
# Nothing is fetched: the only foreign package, `loom`, serves the model check and is in no program.
RUN sed -i '/^loom = /d' crates/streamlog-pim/Cargo.toml && cargo build --release --offline -p streamlog-gate && mkdir /log

FROM scratch
COPY --from=build /src/target/release/streamlog-gate /streamlog-gate
COPY apps/gate/policy /policy
# The log belongs to the user without rights as which the gate runs.
COPY --from=build --chown=65534:65534 /log /log
USER 65534:65534
VOLUME /log
EXPOSE 7070
# Each line of a log is written before its answer is given, so the gate may be ended at any moment.
STOPSIGNAL SIGKILL
ENTRYPOINT ["/streamlog-gate", "--listen", "0.0.0.0:7070", "--policy", "/policy", "--log", "/log"]
