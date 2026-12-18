# Drivers of antibiotic expenditure in China, 2015-2022
# Analysis of annual and monthly procurement aggregates in R 4.5.1
# Rscript analysis.R study INPUT OUTPUT [MODULE]
# Rscript analysis.R demo [MODULE]   (simulated data)
# MODULE: all (default), descriptive, core, strata, covid, supplementary

years <- 2015:2022
routes <- c("Oral", "Parenteral")
aware_groups <- c("Access", "Watch", "Reserve", "Not recommended", "Other")
regions <- c("East", "Central", "West", "Northeast")

read_table <- function(folder, name, id = NULL) {
  classes <- if (is.null(id)) NA else setNames("character", id)
  x <- read.csv(file.path(folder, paste0(name, ".csv")), colClasses = classes,
                fileEncoding = "UTF-8-BOM", check.names = FALSE, na.strings = c("", "NA"))
  stopifnot(nrow(x) > 0, !anyDuplicated(names(x)))
  x
}

check_fields <- function(x, fields, numeric_fields = character()) {
  if (!all(fields %in% names(x)) || anyNA(x[fields])) stop("A required column or value is missing.")
  for (v in x[fields]) {
    if (is.character(v) && any(!nzchar(v) | v != trimws(v))) stop("Labels must be nonempty and have no leading or trailing spaces.")
  }
  for (v in numeric_fields)
    if (!is.numeric(x[[v]]) || any(!is.finite(x[[v]]))) stop("Invalid numbers in ", v)
}

save_table <- function(x, folder, name) {
  dir.create(folder, recursive = TRUE, showWarnings = FALSE)
  write.csv(x, file.path(folder, paste0(name, ".csv")), row.names = FALSE, na = "")
}

# 1. National and regional expenditure, 31 provinces
# Convert nominal expenditure to 2022 CNY using the annual national CPI.
cpi_factors <- function(x) {
  x <- x[order(x$year), ]
  rates <- x$cpi_previous_year_100
  stopifnot(identical(as.integer(x$year), years), all(x$year == years),
            is.numeric(rates), all(is.finite(rates) & rates > 0))
  x$factor_to_2022 <- rev(cumprod(rev(c(rates[-1] / 100, 1))))
  x
}

change <- function(v, base, power = 1) {
  100 * ((v / ifelse(base > 0, base, NA_real_))^power - 1)
}

growth <- function(x, groups = character(), monthly = FALSE) {
  keys <- c(groups, "year", if (monthly) "month")
  x <- x[do.call(order, unname(x[keys])), ]
  g <- if (length(groups)) interaction(x[groups], drop = TRUE) else rep(1, nrow(x))
  lag_pct <- function(v, k) change(v, c(rep(NA_real_, k), head(v, -k)))
  x$yoy_pct <- ave(x$real_cny, g, FUN = function(v) lag_pct(v, if (monthly) 12 else 1))
  if (monthly) x$mom_pct <- ave(x$real_cny, g, FUN = function(v) lag_pct(v, 1))
  else x$cagr_pct <- ave(x$real_cny, g, FUN = function(v) change(tail(v, 1), v[1], 1/7))
  x
}

atc_ranks <- function(x) {
  z <- x[x$year == 2022, c("atc4", "region", "spend_cny")]
  names(z)[2] <- "scope"
  z <- aggregate(spend_cny ~ atc4 + scope, rbind(z, transform(z, scope = "National")), sum)
  total <- ave(z$spend_cny, z$scope, FUN = sum)
  z$share_pct <- 100 * z$spend_cny / ifelse(total > 0, total, NA_real_)
  z$rank <- ave(z$share_pct, z$scope, FUN = function(v) rank(-v, ties.method = "min", na.last = "keep"))
  top <- subset(z, scope == "National" & rank <= 10)
  codes <- top$atc4[order(top$rank, top$atc4)]
  scopes <- c("National", sort(regions))
  grid <- expand.grid(scope = scopes, atc4 = codes, stringsAsFactors = FALSE)
  z <- merge(grid, z, by = c("atc4", "scope"), all.x = TRUE)
  z$year <- rep(2022L, nrow(z))
  z[order(match(z$atc4, codes), match(z$scope, scopes)), ]
}

descriptive <- function(x, cpi, map, pop, out) {
  monthly <- "month" %in% names(x)
  time <- c("year", if (monthly) "month")
  optional <- intersect(c("generic_name", "route", "atc4", "atc3", "aware", "management"), names(x))
  check_fields(x, c("province", time, "spend_cny", optional), c(time, "spend_cny"))
  check_fields(pop, c("province", "year", "population_persons"), c("year", "population_persons"))
  stopifnot(setequal(x$province, map$province), setequal(x$year, years), all(x$spend_cny >= 0),
            nrow(unique(x[c("province", time)])) == 248 * if (monthly) 12 else 1,
            setequal(pop$year, years), setequal(pop$province, map$province), nrow(pop) == 248,
            !anyDuplicated(pop[c("province", "year")]), all(pop$population_persons > 0),
            all(pop$population_persons %% 1 == 0))
  if (monthly) stopifnot(setequal(x$month, 1:12))
  absent <- setdiff(c("route", "atc4", "aware"), optional)
  if (length(absent))
    warning("Some descriptive tables will be unavailable. Missing: ", paste(absent, collapse = ", "))
  if ("route" %in% optional) stopifnot(all(x$route %in% routes))
  if ("aware" %in% optional) stopifnot(all(x$aware %in% aware_groups))
  if ("atc4" %in% optional) {
    stopifnot(all(grepl("^J01[A-Z]{2}$", x$atc4) | x$atc4 == "Unclassified"))
    atc3 <- ifelse(x$atc4 == "Unclassified", x$atc4, substr(x$atc4, 1, 4))
    if ("atc3" %in% optional) stopifnot(all(x$atc3 == atc3))
    x$atc3 <- atc3
  } else if ("atc3" %in% optional) {
    stopifnot(all(grepl("^J01[A-Z]$", x$atc3) | x$atc3 == "Unclassified"))
  }
  if (anyDuplicated(x[c("province", time, optional)]))
    stop("Duplicate spending rows for the same province, period and categories.")
  area <- function(v) map$region[match(v, map$province)]
  x$region <- area(x$province)
  pop$region <- area(pop$province)
  sum_spending <- function(keys) {
    z <- aggregate(x["spend_cny"], x[keys], sum)
    z$factor_to_2022 <- cpi$factor_to_2022[match(z$year, years)]
    z$real_cny <- z$spend_cny * z$factor_to_2022
    z
  }
  ans <- list(cpi_factors = cpi)
  scopes <- list(national = character(), region = "region", province = c("province", "region"))
  for (s in names(scopes)) {
    g <- scopes[[s]]
    keys <- c(g, "year")
    z <- merge(sum_spending(keys), aggregate(pop["population_persons"], pop[keys], sum), by = keys)
    z$per_resident <- z$real_cny / z$population_persons
    ans[[paste0(s, "_annual")]] <- growth(z, g)
    if (monthly) ans[[paste0(s, "_monthly")]] <- growth(sum_spending(c(g, time)), g, TRUE)
  }
  for (g in intersect(c("route", "atc3", "aware", "management"), names(x))) {
    z <- sum_spending(c(g, "year"))
    total <- ave(z$real_cny, z$year, FUN = sum)
    z$share_pct <- 100 * z$real_cny / ifelse(total > 0, total, NA_real_)
    grid <- expand.grid(unique(x[[g]]), years, stringsAsFactors = FALSE)
    names(grid) <- c(g, "year")
    ans[[paste0("national_", g, "_annual")]] <- growth(merge(grid, z, all.x = TRUE), g)
  }
  if ("atc4" %in% optional) ans$table1_atc4_2022 <- atc_ranks(x)
  # Apply the same cut points to all province-years in Figure 1.
  v <- ans$province_annual$per_resident
  probs <- (1:4)/5
  cuts <- quantile(v, probs, names = FALSE)
  ans$province_annual$quintile <- findInterval(v, cuts, left.open = TRUE) + 1L
  ans$figure1_quintiles <- data.frame(probability = probs, cut_cny = cuts)
  ans$figure1_panels <- subset(ans$province_annual, year %in% c(2015, 2018, 2020, 2022),
                              select = c(province, year, per_resident, quintile))
  if (!is.null(out))
    for (s in setdiff(names(ans), "national_management_annual")) save_table(ans[[s]], out, s)
  invisible(ans)
}

# 2. Addis-Magrini decomposition of nominal expenditure
# E = P * Q * R. Value the base-year quantities at each year's cost per DDD.
indices <- function(x, dimension, group, period = years) {
  stopifnot(setequal(x$year, period), !anyDuplicated(x[c("key", "year")]))
  base <- x[x$year == period[1], ]
  if (nrow(x) != nrow(base) * length(period)) stop("Incomplete basket in ", group)
  q0 <- base$ddd
  v0 <- sum(base$spend_cny)
  weighted <- q0 > 0
  do.call(rbind, lapply(period, function(y) {
    z <- x[x$year == y, ]
    stopifnot(setequal(z$key, base$key))
    z <- z[match(base$key, z$key), ]
    q <- sum(z$ddd)
    v <- sum(z$spend_cny)
    price <- ifelse(z$ddd > 0, z$spend_cny / z$ddd, z$reference_unit_price)
    if (anyNA(price[weighted])) stop("Missing reference price in ", group, " / ", y)
    basket <- if (y == period[1]) v0 else sum(price[weighted] * q0[weighted])
    E <- v / v0
    P <- basket / v0
    Q <- q / sum(q0)
    R <- (v / q) / (basket / sum(q0))
    stopifnot(all(is.finite(c(E,P,Q,R))), min(E,P,Q,R) > 0,
              abs(E - P*Q*R) <= 1e-10 * max(1, E))
    data.frame(dimension, group, base_year = period[1], year = y, E, P, Q, R,
               n_items = length(q0), n_base_items = sum(weighted), n_current_items = sum(z$ddd > 0),
               n_new_since_base = sum(!weighted & z$ddd > 0), n_reference_prices = sum(weighted & z$ddd == 0),
               spend_cny = v, ddd = q, mean_cost_per_ddd = v/q,
               cost_of_base_basket_cny = basket, identity_error = E - P*Q*R)
  }))
}

# 3. Pooled and stratified estimates for the eight selected provinces
# The regional and EML rows are separate aggregations of the study sample.
decompose_study <- function(x, module, out) {
  measures <- c("year", "spend_cny", "ddd")
  if (module == "core") x <- x[x$sample == "Overall", ]
  if (module == "strata") x <- x[x$sample != "Fixed", ]
  check_fields(x, c("sample", "item_id", "route", measures), measures)
  stopifnot(all(x$route %in% routes), all(x$ddd >= 0 & x$spend_cny >= 0),
            all((x$ddd == 0) == (x$spend_cny == 0)), "reference_unit_price" %in% names(x))
  p <- x$reference_unit_price
  if (!all(is.na(p))) stopifnot(is.numeric(p))
  stopifnot(!any(is.nan(p)), all(is.na(p) | (is.finite(p) & p > 0 & x$ddd == 0)))
  x$key <- paste(x$item_id, x$route, sep = "\r")
  fixed <- x[x$sample == "Fixed", ]
  x <- x[x$sample != "Fixed", ]
  pooled <- x[x$sample == "Overall", ]
  check_fields(pooled, c("atc3", "aware"))
  stopifnot(all(grepl("^[A-Z][0-9]{2}[A-Z]$", pooled$atc3)), all(pooled$aware %in% aware_groups),
            !anyDuplicated(unique(pooled[c("key", "atc3", "aware")])$key))
  if (any(!grepl("^J01", pooled$atc3)))
    warning("Overall contains non-J01 items. The ATC analysis is restricted to J01. Check the inclusion criteria.")
  overall <- indices(pooled, "overall", "Overall")
  if (module %in% c("core", "all")) save_table(overall, file.path(out, "02_decomposition"), "overall")
  region <- NULL
  if (module != "core") {
    status <- c("EML", "Non-EML")
    stopifnot(setequal(pooled$route, routes))
    by_group <- function(d, field, groups, dim = field, period = years) {
      do.call(rbind, lapply(groups, function(g) indices(d[d[[field]] == g, ], dim, g, period)))
    }
    region <- by_group(x, "sample", regions, "region")
  }
  if (module %in% c("all", "strata")) {
    stopifnot(setequal(x$sample, c("Overall", regions, status)))
    atc <- grep("^J01", sort(unique(pooled$atc3)), value = TRUE)
    if (!length(atc)) stop("No J01 groups.")
    expected <- paste0("J01", c("A", "B", "C", "D", "E", "F", "G", "M", "R", "X"))
    absent <- c(setdiff(expected, atc), setdiff(aware_groups, pooled$aware))
    if (length(absent)) warning("Missing strata: ", paste(absent, collapse = ", "))
    # EML status is available for the 2020-2022 comparison.
    eml <- by_group(x, "sample", status, "eml", 2020:2022)
    strata <- rbind(region, by_group(pooled, "route", sort(routes)), by_group(pooled, "atc3", atc),
                    by_group(pooled, "aware", sort(unique(pooled$aware))), eml)
    shares <- eml[c("year","group","spend_cny","ddd","mean_cost_per_ddd")]
    shares$spend_share_pct <- 100 * shares$spend_cny / ave(shares$spend_cny, shares$year, FUN = sum)
    shares$ddd_share_pct <- 100 * shares$ddd / ave(shares$ddd, shares$year, FUN = sum)
    for (part in list(region, eml)) {
      sums <- aggregate(cbind(spend_cny, ddd) ~ year, part, sum)
      for (v in c("spend_cny", "ddd")) {
        ref <- overall[[v]][match(sums$year, overall$year)]
        mismatch <- abs(sums[[v]] - ref) > 1e-10 * pmax(1, ref)
        if (any(mismatch))
          warning("Check coverage of ", part$dimension[1], " / ", v,
                  " against Overall in ", paste(sums$year[mismatch], collapse = ", "))
      }
    }
    save_table(strata, file.path(out, "03_stratified"), "stratified")
    save_table(shares, file.path(out, "03_stratified"), "eml_shares")
  }
  invisible(list(overall = overall, pooled = pooled, region = region, fixed = fixed))
}

# 4. COVID-19 policy indices and log monthly expenditure, 2020-2022
# Province and year-month fixed effects. Each coefficient corresponds to 10 index points.
# Restricted wild cluster bootstrap with province-level Rademacher weights.
# PCG64 seed 20261007. Assign weights in the order of the sorted province labels.
draw_signs <- function(B) {
  a <- c(63045, 40908, 57188, 17285, 23972, 8134, 60677, 9056)
  inc <- c(4923, 18824, 35893, 58624, 65243, 15748, 12567, 16834)
  x <- rbind(c(52880, 56649, 33250, 62574, 59503, 51923, 57184, 272))
  # Advance one or more states by x -> (a*x + inc) mod 2^128.
  advance <- function(state, add = inc) {
    M <- toeplitz(a)
    M[lower.tri(M)] <- 0
    y <- sweep(state %*% M, 2, add, "+")
    for (j in 1:7) y[, j+1] <- y[, j+1] + floor(y[, j] / 65536)
    y %% 65536
  }
  # Double the number of consecutive states and the stride together.
  x <- advance(x)
  for (k in 1:16) {
    x <- rbind(x, advance(x))
    inc <- advance(rbind(inc))[1, ]
    a <- advance(rbind(a), numeric(8))[1, ]
  }
  # Take the high bit of each byte after PCG's XOR and right rotation.
  block <- 8L * nrow(x)
  row <- rep(seq_len(nrow(x)), each = 8)
  signs <- integer(block * ceiling(31 * B / block))
  for (i in seq(0, length(signs) - 1, by = block)) {
    bits <- (floor(x[row, 8] / 1024) + seq(7, 63, 8)) %% 64
    word <- bitwXor(x[, 1:4], x[, 5:8])[row + nrow(x) * floor(bits / 16)]
    high <- bitwAnd(bitwShiftR(word, bits %% 16), 1L)
    signs[i + seq_len(block)] <- 2L * high - 1L
    x <- advance(x)
  }
  matrix(signs[seq_len(31 * B)], nrow = 31, byrow = TRUE)
}

# Invert two-sided tests of H0: beta = b to obtain the 95% confidence interval.
bootstrap_ci <- function(beta, se, pvalue) {
  outside <- vapply(c(-1, 1), function(direction) {
    for (step in 2^(1:9)) {
      b <- beta + direction * step * se
      if (pvalue(b) < 0.05) return(b)
    }
    stop("Could not bracket the confidence interval.")
  }, 0.0)
  grid <- seq(outside[1], outside[2], length.out = 401)
  prob <- vapply(grid, pvalue, 0.0)
  if (sum(diff(prob >= 0.05) != 0) != 2) stop("Disconnected confidence set.")
  limits <- vapply(outside, function(reject) {
    accept <- beta
    for (i in 1:45) {
      mid <- (reject + accept) / 2
      if (pvalue(mid) >= 0.05) accept <- mid else reject <- mid
    }
    (reject + accept) / 2
  }, 0.0)
  list(limits = limits, grid = grid, prob = prob)
}

policy_model <- function(panel, spec, policy, controls, signs) {
  d <- panel[!is.na(panel[[policy]]), ]
  x <- d[[policy]] / 10
  y <- log(d$expenditure_10000_CNY)
  groups <- as.integer(d$province)
  G <- nrow(signs)
  B <- ncol(signs)
  Z <- model.matrix(~ province + factor(period), d)
  if (length(controls)) Z <- cbind(as.matrix(d[controls]), Z)
  X <- cbind(x, Z)
  n <- nrow(X)
  k <- ncol(X)
  fit <- qr(X)
  if (fit$rank != k) stop("Rank-deficient model.")
  basis <- qr.Q(fit)
  nuisance <- qr(Z)
  xr <- qr.resid(nuisance, x)
  yr <- qr.resid(nuisance, y)
  a <- xr / sum(xr * xr)
  beta <- sum(a * y)
  cr1 <- (G / (G - 1)) * ((n - 1) / (n - k))
  cluster_se <- function(u) sqrt(cr1 * sum(rowsum(a * u, groups, reorder = FALSE)^2))
  se <- cluster_se(qr.resid(fit, y))
  stopifnot(is.finite(se), se > 0, abs(beta - qr.coef(fit, y)[1]) < 1e-8)

  # Under H0 the restricted residual is yr - b*xr. Reuse the quadratic variance terms.
  A <- rowsum(a * basis, groups, reorder = FALSE)
  project <- function(v) {
    D <- matrix(0, n, G)
    D[cbind(seq_len(n), groups)] <- v
    t <- drop(crossprod(a, D))
    list(t = t, K = diag(t) - A %*% crossprod(basis, D))
  }
  sy <- project(yr)
  sx <- project(xr)
  n0 <- nx <- d00 <- d01 <- d11 <- numeric(B)
  for (start in seq.int(1L, B, by = 16384L)) {
    j <- seq.int(start, min(start + 16383L, B))
    w <- signs[, j, drop = FALSE]
    n0[j] <- crossprod(sy$t, w)
    nx[j] <- crossprod(sx$t, w)
    u <- sy$K %*% w
    v <- sx$K %*% w
    d00[j] <- colSums(u * u)
    d01[j] <- colSums(u * v)
    d11[j] <- colSums(v * v)
  }
  t_star <- function(b) {
    variance <- cr1 * (d00 - 2*b*d01 + b*b*d11)
    if (min(variance) <= 0) stop("Degenerate bootstrap variance.")
    (n0 - b*nx) / sqrt(variance)
  }
  pvalue <- function(b) (1 + sum(abs(t_star(b)) >= abs((beta - b) / se))) / (B + 1)
  # Compare the bootstrap t statistics with direct OLS fits for the first five draws.
  errors <- vapply(c(0, beta, beta - 2*se), function(b) {
    e <- qr.resid(nuisance, y - b*x)
    t <- t_star(b)
    max(vapply(1:5, function(j) {
      ys <- y - e + e * signs[groups, j]
      abs((qr.coef(fit, ys)[1] - b) / cluster_se(qr.resid(fit, ys)) - t[j])
    }, 0.0))
  }, 0.0)
  stopifnot(max(errors) < 1e-7)
  ci <- bootstrap_ci(beta, se, pvalue)
  p_boot <- pvalue(0)
  crit <- qt(0.975, G - 1)
  pct <- function(v) 100 * expm1(v)
  row <- data.frame(
    set_id = spec, policy, n, clusters = G, parameters = k, beta, se_CR1 = se,
    change_pct = pct(beta), conventional_ci_low_pct = pct(beta - crit * se),
    conventional_ci_high_pct = pct(beta + crit * se), conventional_p = 2 * pt(-abs(beta / se), G - 1),
    bootstrap_ci_low_beta = ci$limits[1], bootstrap_ci_high_beta = ci$limits[2],
    bootstrap_ci_low_pct = pct(ci$limits[1]), bootstrap_ci_high_pct = pct(ci$limits[2]),
    bootstrap_p = p_boot, bootstrap_p_MCSE = sqrt(p_boot * (1 - p_boot) / B))
  list(row = row, scan = data.frame(set_id = spec, policy, beta = ci$grid, p_value = ci$prob),
       checks = data.frame(set_id = spec, policy, max_direct_refit_t_error = max(errors)))
}

covid <- function(d, provinces, B, out) {
  controls <- c("log_population", "current_beds_per_1000", "log_current_gdp_per_resident")
  fields <- c("expenditure_10000_CNY", "si_mean", "chi_mean", controls)
  check_fields(d, c("province", "period", fields), fields)
  d <- d[order(d$province, d$period, method = "radix"), ]
  months <- format(seq(as.Date("2020-01-01"), by = "month", length.out = 36), "%Y-%m")
  stopifnot(setequal(d$province, provinces), all(table(d$province) == 36),
            identical(d$period, rep(months, 31)), all(d$expenditure_10000_CNY > 0),
            all(d$current_beds_per_1000 >= 0))
  for (g in controls) {
    v <- matrix(d[[g]], nrow = 12)
    stopifnot(all(abs(sweep(v, 2, v[1, ], "-")) <= 1e-10 * (1 + abs(v))))
  }
  for (g in c("si", "chi")) {
    v <- d[[paste0(g, "_mean")]]
    stopifnot(all(v >= 0 & v <= 100))
    d[[paste0(g, "_lag1")]] <- ifelse(d$period == months[1], NA_real_, c(NA, head(v, -1)))
  }
  d$province <- factor(d$province, levels = unique(d$province))
  labels <- c(si_mean = "SI", chi_mean = "CHI", si_lag1 = "SI, one-month lag", chi_lag1 = "CHI, one-month lag")
  specs <- list(FE = character(), CURRENT = controls)
  model <- c(FE = "Fixed effects only", CURRENT = "Fixed effects and current-year covariates")
  signs <- draw_signs(B)
  fits <- list()
  for (s in names(specs)) for (p in names(labels))
    fits[[length(fits) + 1]] <- policy_model(d, s, p, specs[[s]], signs)
  collect <- function(field) do.call(rbind, lapply(fits, "[[", field))
  tab <- collect("row")
  save_table(tab, out, "model_estimates")
  save_table(collect("scan"), out, "confidence_function_scan")
  save_table(collect("checks"), out, "validation")
  # Report very small P values as bounds in the display tables only.
  s14 <- data.frame("Policy index (per 10 points)" = unname(labels), check.names = FALSE)
  for (s in names(specs)) {
    r <- tab[tab$set_id == s, ]
    p <- ifelse(r$conventional_p < 0.001, "P < 0.001", sprintf("P = %.3f", r$conventional_p))
    s14[[model[[s]]]] <- sprintf("%.2f%% (95%% CI %+.2f%% to %+.2f%%), %s", r$change_pct,
      r$conventional_ci_low_pct, r$conventional_ci_high_pct, p)
  }
  s15 <- data.frame(Model = unname(model[tab$set_id]),
    "Policy index (per 10 points)" = unname(labels[tab$policy]),
    "Expenditure difference (%)" = sprintf("%.2f", tab$change_pct),
    "Bootstrap 95% CI (%)" = sprintf("%+.3f to %+.3f", tab$bootstrap_ci_low_pct, tab$bootstrap_ci_high_pct),
    "Bootstrap P" = ifelse(tab$bootstrap_p < 0.0001, "<0.0001", sprintf("%.4f", tab$bootstrap_p)),
    check.names = FALSE)
  save_table(s14, out, "S14_display")
  save_table(s15, out, "S15_display")
}

# 5. Sensitivity and supplementary analyses

# Tables S2, S3, S12 and S13. Revalue the basket using each base year's DDDs.
period_comparisons <- function(d, out) {
  ref <- d$overall
  if (!nrow(d$fixed)) stop("Provide Fixed cohort totals for 2015 and 2022 in items.csv.")
  fixed <- indices(d$fixed, "cohort", "Fixed", c(2015, 2022))
  b16 <- indices(subset(d$pooled, year %in% c(2016, 2022)), "overall", "Overall", c(2016, 2022))
  b19 <- indices(subset(d$pooled, year >= 2019), "overall", "Overall", 2019:2022)
  cols <- c("base_year", "year", "E", "P", "Q", "R")
  sensitivity <- rbind(ref, fixed, b16)
  save_table(sensitivity[sensitivity$year == 2022, c("group", cols)], out, "S2_S3_sensitivity")
  periods <- rbind(ref[ref$year == 2019, cols], b19[cols])
  for (v in c("E", "P", "Q", "R")) periods[[paste0(v, "_change_pct")]] <- 100 * (periods[[v]] - 1)
  save_table(periods, out, "S12_S13_periods")
}

# Tables S6 and S7. Nominal CNY per DDD, converted at the 2019 GDP PPP rate.
international <- function(x, benchmarks, out) {
  ppp <- 4.059609413
  x <- subset(x, year == 2019 & aware %in% c("Access", "Watch", "Reserve"))
  stopifnot(setequal(x$aware, c("Access", "Watch", "Reserve")))
  z <- aggregate(cbind(spend_cny, ddd) ~ aware + route, x, sum)
  z$spend_share_pct <- 100 * z$spend_cny / ave(z$spend_cny, z$aware, FUN = sum)
  z$ddd_share_pct <- 100 * z$ddd / ave(z$ddd, z$aware, FUN = sum)
  total <- aggregate(cbind(spend_cny, ddd) ~ aware, z, sum)
  stopifnot(all(total$ddd > 0), !anyDuplicated(benchmarks[c("aware", "route")]))
  z <- rbind(transform(total, route = "All", spend_share_pct = 100, ddd_share_pct = 100), z)
  z$cny_per_ddd <- ifelse(z$ddd > 0, z$spend_cny / z$ddd, NA_real_)
  z$international_dollars_per_ddd <- z$cny_per_ddd / ppp
  z <- merge(z, benchmarks, by = c("aware", "route"), all.x = TRUE)
  check_fields(z, "median", "median")
  save_table(z, out, "S6_S7_benchmarks")
}

# Table S9. Standardise E and Q by the change in the sampled population.
population_indices <- function(d, map, pop, out) {
  p <- merge(pop, subset(map, decomposition == 1), by = "province")
  p$group <- p$region
  p <- aggregate(population_persons ~ group + year, rbind(p, transform(p, group = "Overall")), sum)
  z <- rbind(d$overall, d$region)[c("group", "year", "E", "P", "Q", "R")]
  z <- merge(z, p, by = c("group", "year"), all.x = TRUE)
  base <- z[z$year == 2015, ]
  ratio <- z$population_persons / base$population_persons[match(z$group, base$group)]
  stopifnot(all(is.finite(ratio) & ratio > 0))
  z$population_change_pct <- 100 * (ratio - 1)
  z$E_per_resident <- z$E / ratio
  z$Q_per_resident <- z$Q / ratio
  save_table(z, out, "S9_population")
}

# Table S10. Rank all 31 provinces. The table shows the first ten rows by resident rank.
service_ranks <- function(prov, services, out) {
  x <- subset(prov, year == 2022)
  counts <- c("hospital_admissions", "primary_admissions", "hospital_visits", "primary_visits")
  check_fields(services, c("province", "year", counts), c("year", counts))
  stopifnot(all(services$year == 2022), setequal(services$province, x$province),
            !anyDuplicated(services$province), all(services[counts] >= 0))
  z <- merge(x, services[c("province", "year", counts)], by = c("province", "year"))
  admissions <- z$hospital_admissions + z$primary_admissions
  visits <- z$hospital_visits + z$primary_visits
  stopifnot(all(admissions > 0 & visits > 0))
  descending <- function(v) rank(-v, ties.method = "min")
  tab <- data.frame(province = z$province, per_resident = z$per_resident,
                    per_admission = z$real_cny / admissions, per_visit = z$real_cny / visits)
  tab$resident_rank <- descending(tab$per_resident)
  tab$admission_rank <- descending(tab$per_admission)
  tab$visit_rank <- descending(tab$per_visit)
  tab$admission_rank_change <- tab$resident_rank - tab$admission_rank
  tab$visit_rank_change <- tab$resident_rank - tab$visit_rank
  save_table(tab[order(tab$resident_rank, tab$province), ], out, "S10_rankings")
}

# Table S11. Determine the first procurement year by generic name across both routes.
first_observed <- function(x, out) {
  x <- x[x$ddd > 0, ]
  first <- aggregate(year ~ item_id, x, min)
  x$baseline <- first$year[match(x$item_id, first$item_id)] == 2015
  by_group <- function(g) {
    a <- x[x$aware == g, ]
    totals <- function(z, y) colSums(z[z$year == y, c("spend_cny", "ddd")])
    unit_cost <- function(v) if (v[2] > 0) v[1] / v[2] else NA_real_
    end <- totals(a, 2022)
    stopifnot(all(end > 0))
    row <- function(z, status) {
      b <- totals(z, 2015)
      t <- totals(z, 2022)
      data.frame(aware = g, status, n_generics = length(unique(z$item_id)),
        spend_cny_2015 = b[1], spend_cny_2022 = t[1], ddd_2015 = b[2], ddd_2022 = t[2],
        cny_per_ddd_2015 = unit_cost(b), cny_per_ddd_2022 = unit_cost(t),
        spend_change_pct = change(t[1], b[1]), ddd_change_pct = change(t[2], b[2]),
        cost_change_pct = change(unit_cost(t), unit_cost(b)),
        spend_share_2022_pct = 100 * t[1] / end[1], ddd_share_2022_pct = 100 * t[2] / end[2],
        row.names = NULL)
    }
    rbind(row(a, "All"), row(a[a$baseline, ], "Baseline"), row(a[!a$baseline, ], "Subsequent"))
  }
  save_table(rbind(by_group("Watch"), by_group("Access")), out, "S11_first_observed")
}

# Tables S1 and S16. Compare nominal totals and describe each classification independently.
national_comparisons <- function(a, hospitals, out) {
  fields <- c("year", "hospitals", "mean_expense_cny")
  check_fields(hospitals, fields, fields)
  stopifnot(setequal(hospitals$year, years), !anyDuplicated(hospitals$year),
            all(hospitals$hospitals > 0 & hospitals$mean_expense_cny > 0))
  z <- merge(a$national_annual, hospitals[fields], by = "year")
  save_table(data.frame(year = z$year, antibiotics_cny = z$spend_cny,
             pharmaceuticals_cny = as.double(z$hospitals) * z$mean_expense_cny), out, "S1_hospital_expenses")
  categories <- function(x, field, system) {
    data.frame(classification = system, category = x[[field]], x[c("year", "spend_cny", "real_cny", "share_pct")])
  }
  domestic <- categories(a$national_management_annual, "management", "Management")
  who <- categories(a$national_aware_annual, "aware", "AWaRe")
  save_table(rbind(domestic, who), out, "S16_classifications")
}

# Run the selected analyses and record the R version and bootstrap settings.
run_study <- function(mode = "demo", input = NULL, output = NULL, module = "all") {
  stopifnot(mode %in% c("demo", "study"), module %in% c("all", "descriptive", "core", "strata", "covid", "supplementary"))
  demo <- mode == "demo"
  demo_note <- "SIMULATED DATA ONLY. Demo outputs are illustrative and are not study findings."
  tmp <- tempfile()
  dir.create(tmp)
  on.exit(unlink(tmp, recursive = TRUE))
  ref <- file.path(tmp, "resources")
  wants <- function(name) module == "all" || module %in% name
  national <- wants(c("descriptive", "supplementary"))
  decomposition <- wants(c("core", "strata", "supplementary"))
  extra <- wants("supplementary")
  refs <- c(if (national || wants("covid")) "provinces",
            if (national) c("cpi", "population"), if (extra) "benchmarks")
  samples <- c(if (national) "spending", if (decomposition) "items",
               if (wants("covid")) "monthly_input", if (extra) c("services", "hospital_expenses"))
  files <- c(if (length(refs)) paste0("resources/", refs, ".csv"),
             if (demo) paste0("simulated_data/", samples, ".csv"))
  if (length(files)) {
    entries <- unzip("inputs.zip", list = TRUE)$Name
    stopifnot(!anyDuplicated(entries), all(files %in% entries))
    unzip("inputs.zip", files = files, exdir = tmp)
  }
  if (demo) {
    input <- file.path(tmp, "simulated_data")
    if (is.null(output)) output <- if (module == "all") "demo_results" else paste0("demo_", module)
    message(demo_note)
  } else {
    if (is.null(input) || is.null(output)) stop("Supply input and output folders.")
  }
  stopifnot(dir.exists(input), nzchar(output))
  if (length(list.files(output, all.files = TRUE, no.. = TRUE))) stop("Choose an empty output folder.")
  dir.create(output, recursive = TRUE, showWarnings = FALSE)
  stopifnot(dir.exists(output))
  if (national || wants("covid")) {
    map <- read_table(ref, "provinces", "province")
    check_fields(map, c("province", "region", "decomposition"))
    stopifnot(nrow(map) == 31, !anyDuplicated(map$province), setequal(map$region, regions))
    stopifnot(all(map$decomposition %in% 0:1), sum(map$decomposition) == 8)
  }
  if (national) {
    cpi <- cpi_factors(read_table(ref, "cpi"))
    pop <- read_table(ref, "population", "province")
    spending <- read_table(input, "spending", "province")
    if (extra) {
      check_fields(spending, c("aware", "management"))
      stopifnot(setequal(spending$management, c("Non-restricted", "Restricted", "Highly restricted")))
    }
    a <- descriptive(spending, cpi, map, pop, if (wants("descriptive")) file.path(output, "01_descriptive"))
  }
  if (decomposition)
    d <- decompose_study(read_table(input, "items", "item_id"), module, output)
  if (extra) {
    folder <- file.path(output, "05_supplementary")
    period_comparisons(d, folder)
    population_indices(d, map, pop, folder)
    international(d$pooled, read_table(ref, "benchmarks"), folder)
    first_observed(d$pooled, folder)
    service_ranks(a$province_annual, read_table(input, "services", "province"), folder)
    national_comparisons(a, read_table(input, "hospital_expenses"), folder)
  }
  B <- if (demo) 9999L else 999999L
  if (wants("covid"))
    covid(read_table(input, "monthly_input", "province"), map$province, B, file.path(output, "04_covid"))
  label <- if (demo) demo_note else "External inputs."
  writeLines(c(label, module, R.version.string,
               if (wants("covid")) paste("PCG64 seed 20261007, draws", B)), file.path(output, "RUN.txt"))
  message("Saved to ", output)
  invisible(output)
}

if (sys.nframe() == 0L) {
  args <- commandArgs(trailingOnly = TRUE)
  if (!length(args)) run_study()
  else if (args[1] == "demo" && length(args) <= 2) run_study(module = if (length(args) == 2) args[2] else "all")
  else if (args[1] == "study" && length(args) %in% 3:4) do.call(run_study, as.list(args))
  else stop("Use demo [MODULE] or study INPUT OUTPUT [MODULE].")
}
