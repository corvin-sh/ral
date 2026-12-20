FROM rust:1-bookworm AS build
RUN cargo install --git https://github.com/corvin-sh/ral --locked ral-lang
FROM ghcr.io/charmbracelet/vhs
RUN apt-get update -qq && apt-get install -y -qq z3 >/dev/null
COPY --from=build /usr/local/cargo/bin/ralc /usr/local/bin/ralc
