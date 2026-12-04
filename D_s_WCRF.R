library(Metrics)
library(data.table)
library(Rsolnp)
library(MASS)
library(kernlab)
library(expm)
library(pracma)
library(Matching)
library(Matrix)
library(MatchIt)
library(mvtnorm)
library(quadprog)
library(Biobase)
library(mgcv)
library(splines)
library(strucchange)
library(tmvtnorm)
library(grf)
library(randomForest)
library(htetree)
library(rpart)
library(bartCause)
library(tidyr)
library(ggplot2)
library(reshape2)
library(bartcs)
library(xgboost)
library(dplyr)

# ============================================================
# Under real data, we compute the mean and standard deviation of
# ASE and AAE for the WCRF, CRF, WRF, Cesaro RF, R, DR, and BART methods.
# ============================================================

matpower = function(a,alpha){
  a = round((a + t(a))/2,7); tmp = eigen(a)
  return(tmp$vectors%*%diag((tmp$values)^alpha)%*%t(tmp$vectors))
}

discretize=function(y,h){
  n=length(y)
  m=floor(n/h)
  y=y+.00001*mean(y)*rnorm(n)
  yord = y[order(y)]
  divpt=numeric();for(i in 1:(h-1)) divpt = c(divpt,yord[i*m+1])
  y1=rep(0,n);y1[y<divpt[1]]=1;y1[y>=divpt[h-1]]=h
  for(i in 2:(h-1)) y1[(y>=divpt[i-1])&(y<divpt[i])]=i
  return(y1)
}

sir=function(x,y,h,r,ytype){
  p=ncol(x);n=nrow(x)
  signrt=matpower(var(x),-1/2)
  xc=t(t(x)-apply(x,2,mean))
  xst=xc%*%signrt
  if(ytype=="continuous") ydis=discretize(y,h)
  if(ytype=="categorical") ydis=y
  yless=ydis;ylabel=numeric()
  for(i in 1:n) {if(var(yless)!=0) {ylabel=
    c(ylabel,yless[1]);yless=yless[yless!=yless[1]]}}
  ylabel=c(ylabel,yless[1])
  prob=numeric();exy=numeric()
  for(i in 1:h) prob=c(prob,length(ydis[ydis==ylabel[i]])/n)
  for(i in 1:h) exy=rbind(exy,apply(xst[ydis==ylabel[i],],2,mean))
  sirmat=t(exy)%*%diag(prob)%*%exy
  return(list(sirmat=sirmat,yhat=signrt%*%eigen(sirmat)$vectors[,1:r]))
}

save=function(x,y,h,r,ytype){
  p=ncol(x);n=nrow(x)
  signrt=matpower(var(x),-1/2)
  xc=t(t(x)-apply(x,2,mean))
  xst=xc%*%signrt
  if(ytype=="continuous") ydis=discretize(y,h)
  if(ytype=="categorical") ydis=y
  yless=y;ylabel=numeric()
  for(i in 1:n) {if(var(yless)!=0) {ylabel=c(ylabel,yless[1]);
  yless=yless[yless!=yless[1]]}}
  ylabel=c(ylabel,yless[1])
  prob=numeric()
  for(i in 1:h) prob=c(prob,length(ydis[ydis==ylabel[i]])/n)
  vxy = array(0,c(p,p,h))
  for(i in 1:h) vxy[,,i] = var(xst[ydis==ylabel[i],])
  savemat=0
  for(i in 1:h){
    savemat=savemat+prob[i]*(vxy[,,i]-diag(p))%*%(vxy[,,i]-diag(p))}
  return(list(savemat= savemat,yhat=signrt%*%eigen(savemat)$vectors[,1:r]))
}

dr = function(x,y,h,r,ytype){
  p=ncol(x);n=nrow(x)
  signrt=matpower(var(x),-1/2)
  xc=t(t(x)-apply(x,2,mean))
  xst=xc%*%signrt
  if(ytype=="continuous") 
    ydis=discretize(y,h)
  if(ytype=="categorical") ydis=y
  yless=ydis;ylabel=numeric()
  for(i in 1:n) {
    if(var(yless)!=0) {ylabel=c(ylabel,yless[1])
    yless=yless[yless!=yless[1]]}}
  ylabel=c(ylabel,yless[1])
  prob=numeric()
  for(i in 1:h) prob=c(prob,length(ydis[ydis==ylabel[i]])/n)
  vxy = array(0,c(p,p,h));exy=numeric()
  for(i in 1:h) {
    vxy[,,i]=var(xst[ydis==ylabel[i],])
    exy=rbind(exy,apply(xst[ydis==ylabel[i],],2,mean))}
  mat1 = matrix(0,p,p);mat2 = matrix(0,p,p)
  for(i in 1:h){
    mat1 = mat1+prob[i]*(vxy[,,i]+exy[i,]%*%t(exy[i,]))%*%
      (vxy[,,i]+exy[i,]%*%t(exy[i,]))
    mat2 = mat2+prob[i]*exy[i,]%*%t(exy[i,])}
  out = 2*mat1+2*mat2%*%mat2+2*sum(diag(mat2))*mat2-2*diag(p)
  return(signrt%*%eigen(out)$vectors[,1:r])
}

bic=function(x,y,h,ytype,criterion,method){
  maximizer=function(x,y)
    return(x[order(y)[length(y)]])
  r=2
  n=dim(x)[1]
  p=dim(x)[2]
  if(method=="sir") candmat=sir(x,y,h,r,ytype)$sirmat
  if(method=="save") candmat=save(x,y,h,r,ytype)$savemat
  if(method=="dr") candmat=dr(x,y,h,r,ytype)$drmat
  out=eigen(candmat)
  lam=out$values
  if(criterion=="lal"){
    gn=numeric();for(k in 0:p){
      if(k==0) gn=c(gn,0) else
        gn=c(gn,sum(lam[1:k])-(2*lam[1])*n^(-1/2)*(log(n))^(1/2)*k)}}
  if(criterion=="zmp"){
    gn=numeric();for(k in 0:(p-1)){
      c1=(lam[1]/3)*(0.5* log(n)+0.1* n^(1/3))/(2*n)
      c2=k*(2*p-k+1)
      gn=c(gn,sum(log(lam[(k+1):p]+1)-lam[(k+1):p])-c1*c2)}
    gn=c(gn,-c1*p*(2*p-p+1))}
  return(list(rhat=maximizer(0:p,gn),rcurve=gn))
}

sun.index<-function(i,S){
  sun.index<-0
  for(j in i:S){
    sun.index<-sun.index+1/j
  }
  return(sun.index)
}


set.seed(123)
n_iterations_target <- 200
n_test <- 200
min_treatment_samples <- 40

method_names <- c(
  "WCRF",
  "CRF",
  "WRF",
  "QRF",
  "RLearner",
  "DRLearner",
  "BART"
)

all_mse <- matrix(
  NA,
  nrow = n_iterations_target,
  ncol = length(method_names)
)
colnames(all_mse) <- method_names


all_mae <- matrix(
  NA,
  nrow = n_iterations_target,
  ncol = length(method_names)
)
colnames(all_mae) <- method_names


all_squared_errors <- list()

all_absolute_errors <- list()

all_rho_bar <- numeric(n_iterations_target)

success_count <- 0
attempt_count <- 0

while(success_count < n_iterations_target) {
  attempt_count <- attempt_count + 1
  
  flush.console()
  
  
  result <- tryCatch({
    dataset_ihdp <- subset(ihdp, select = X1:X25)
    n <- nrow(dataset_ihdp)
    dim_p <- ncol(dataset_ihdp)
    Tr <- ihdp$treatment
    valid_split <- FALSE
    for(attempt in 1:1000) {
      test_idx <- sample(1:n, n_test)
      train_idx <- setdiff(1:n, test_idx)
      
      n_test_treat <- sum(Tr[test_idx] == 1)
      n_test_control <- sum(Tr[test_idx] == 0)
      n_train_treat <- sum(Tr[train_idx] == 1)
      n_train_control <- sum(Tr[train_idx] == 0)
      
      if(n_test_treat >= min_treatment_samples && 
         n_test_control >= min_treatment_samples &&
         n_train_treat >= min_treatment_samples &&
         n_train_control >= min_treatment_samples) {
        valid_split <- TRUE
        break
      }
    }
    
    if(!valid_split) stop("无法找到合适的划分")
    
    Xdata <- as.matrix(dataset_ihdp[train_idx, ])
    ydata <- ihdp$y_factual[train_idx]
    Tr_train <- Tr[train_idx]
    
    Xdata_test <- as.matrix(dataset_ihdp[test_idx, ])
    ydata_test <- ihdp$y_factual[test_idx]
    Tr_test <- Tr[test_idx]
    
    treat.x <- dataset_ihdp[train_idx, ][Tr_train == 1, ]
    contr.x <- dataset_ihdp[train_idx, ][Tr_train == 0, ]
    treat.y <- ihdp$y_factual[train_idx][Tr_train == 1]
    contr.y <- ihdp$y_factual[train_idx][Tr_train == 0]
    
    y_treatment <- ifelse(ihdp$treatment == 1, ihdp$y_factual, ihdp$y_cfactual)
    y_control <- ifelse(ihdp$treatment == 0, ihdp$y_factual, ihdp$y_cfactual)
    ture.effect <- y_treatment - y_control
    ture.effect_test <- ture.effect[test_idx]
    pair.delta <- numeric(length(train_idx))
    bic0 <- bic(x=contr.x, y=contr.y, h=5, ytype="continuous", criterion="lal", method="sir")
    rx0 <- Xdata %*% sir(x=contr.x, y=contr.y, h=5, r=max(1, bic0$rhat), ytype="continuous")$yhat
    bic1 <- bic(x=treat.x, y=treat.y, h=5, ytype="continuous", criterion="lal", method="sir")
    rx1 <- Xdata %*% sir(x=treat.x, y=treat.y, h=5, r=max(1, bic1$rhat), ytype="continuous")$yhat
    std_X_treat <- rx1[Tr_train == 1, , drop = FALSE]
    std_X_treat_contr <- rx1[Tr_train == 0, , drop = FALSE]
    std_X_contr <- rx0[Tr_train == 0, , drop = FALSE]
    std_X_contr_treat <- rx0[Tr_train == 1, , drop = FALSE]
    
    nearest.neighbors.treat <- matchpt(as.matrix(std_X_treat), as.matrix(std_X_treat_contr))[,1]
    nearest.neighbors.contr <- matchpt(as.matrix(std_X_contr), as.matrix(std_X_contr_treat))[,1]
    
    pair.delta[Tr_train == 1] <- treat.y - contr.y[nearest.neighbors.treat]
    pair.delta[Tr_train == 0] <- treat.y[nearest.neighbors.contr] - contr.y
    
    data.train <- data.frame(
      Y = ydata,
      Tr = Tr_train,
      dataset_ihdp[train_idx, ]
    )
    
    formula_vars <- paste0("X", 1:dim_p, collapse = " + ")
    formula <- as.formula(paste("Y ~", formula_vars))
    
    cf <- causalForest(
      formula = formula, 
      data = data.train, 
      treatment = Tr_train,  
      split.Rule = "CT", 
      split.Honest = TRUE, 
      cv.option = "CT",  
      propensity = "CT",
      cv.Honest = TRUE, 
      minsize = 10, 
      mtry = floor(sqrt(dim_p)), 
      split.alpha = 0.5, 
      cv.alpha = 0.6, 
      nodesize = 10, 
      num.trees = 500, 
      ncov_sample = floor(dim_p/3), 
      split.Bucket = TRUE, 
      ncolx = dim_p, 
      sample.size.total = length(train_idx),
      sample.size.train.frac = 0.9, 
      control = rpart.control(cp = 0.01, maxdepth = 12)
    )
    
    
    dataset <- data.matrix(Xdata) 
    
    ps_model <- glm(
      Tr_train ~ .,
      data = data.frame(
        Tr_train = Tr_train,
        Xdata
      ),
      family = binomial(link = "logit")
    )
    
    e_hat <- predict(
      ps_model,
      newdata = data.frame(Xdata),
      type = "response"
    )
    m_model <- xgboost(
      x = dataset,
      y = ydata,
      objective = "reg:squarederror",
      nrounds = 500,
      verbose = 0
    )
    
    m_hat <- predict(
      m_model,
      newdata = dataset
    )
    
    Y_resid <- ydata - m_hat
    W_resid <- Tr_train - e_hat
    
    
    W_resid_safe <- W_resid
    
    W_resid_safe[
      abs(W_resid_safe) < 0.05
    ] <- ifelse(
      W_resid_safe[
        abs(W_resid_safe) < 0.05
      ] >= 0,
      0.05,
      -0.05
    )

    tau_pseudo <- Y_resid / W_resid_safe
    
    tau_weight <- W_resid_safe^2
    
    
    tau_model <- xgboost(
      x = dataset,
      y = tau_pseudo,
      weights = tau_weight,
      objective = "reg:squarederror",
      nrounds = 500,
      verbose = 0
    )
    
    
    RLearner.pred.train <- predict(
      tau_model,
      newdata = dataset
    )
    
    rf_mu1 <- randomForest(x = dataset[Tr_train == 1, ], 
                           y = ydata[Tr_train == 1], 
                           ntree = 500, mtry = 2, nodesize = ceiling(sqrt(n-n_test)))
    rf_mu0 <- randomForest(x = dataset[Tr_train == 0, ], 
                           y = ydata[Tr_train == 0], 
                           ntree = 500, mtry = 2, nodesize = ceiling(sqrt(n-n_test)))
    
    mu1_hat <- predict(rf_mu1, newdata = dataset)
    mu0_hat <- predict(rf_mu0, newdata = dataset)
    
    ps_model <- glm(Tr_train ~ ., 
                    data = data.frame(Tr_train = Tr_train, dataset),
                    family = binomial(link = "logit"))
    e_hat <- predict(ps_model, newdata = data.frame(dataset), type = "response")
    W_resid <- Tr_train - e_hat
    DR_pseudo <- mu1_hat - mu0_hat + 
      Tr_train * (ydata - mu1_hat) / e_hat - 
      (1 - Tr_train) * (ydata - mu0_hat) / (1 - e_hat)
    
    rf_DR <- randomForest(x = dataset, y = DR_pseudo, ntree = 500, mtry = 2, nodesize = ceiling(sqrt(n-n_test)))
    
    DRLearner.pred.train <- predict(rf_DR, newdata = dataset)
    
    bart_fit <- bartc(
      response = ydata,
      treatment = Tr_train,
      confounders = Xdata,
      method.rsp = "bart",
      method.trt = "bart",
      p.scoreAsCovariate = TRUE,
      estimand = "ate",
      keepTrees = TRUE,
      keepCall = FALSE,
      verbose = FALSE)
    BART.pred.train <- fitted(
      bart_fit,
      type = "icate"
    )
    
    BART.pred.train <- as.numeric(
      BART.pred.train
    )
  
    treatment_idx <- which(Tr_train == 1)
    control_idx <- which(Tr_train == 0)
    treatment_sample <- cf$inbag[treatment_idx, ]
    control_sample <- cf$inbag[control_idx, ]
    
    n_trees <- length(cf$trees)
    treatment_indices <- which(cf$treatment == 1)
    control_indices <- which(cf$treatment == 0)
    n_treatment_samples <- length(treatment_indices)
    n_control_samples <- length(control_indices)
    
    nodeMatrix_treatment <- matrix(0, nrow = n_treatment_samples, ncol = n_trees)
    nodeMatrix_control <- matrix(0, nrow = n_control_samples, ncol = n_trees)
    
    for (i in 1:n_trees) {
      tree <- cf$trees[[i]]
      nodeMatrix_treatment[, i] <- tree$where[treatment_indices]
      nodeMatrix_control[, i] <- tree$where[control_indices]
    }
    
    rownames(nodeMatrix_treatment) <- treatment_indices
    rownames(nodeMatrix_control) <- control_indices
    
    count_in_same_node_treatment <- sapply(1:n_trees, function(j){
      column_treatment <- nodeMatrix_treatment[,j]
      unique_elements_treatment <- unique(column_treatment)
      
      count_in_same_node_treatment_thisCol <- sapply(unique_elements_treatment, function(x){
        this_idx_treatment <- which(column_treatment==x)
        if(length(this_idx_treatment) > 0 && !is.null(treatment_sample)) {
          this_count_treatment <- sum(treatment_sample[this_idx_treatment,j], na.rm=TRUE)
        } else {
          this_count_treatment <- length(this_idx_treatment)
        }
        return(max(1, this_count_treatment))
      })
      
      sapply(column_treatment, function(x){
        if(is.na(x)) return(1)
        idx <- which(x == unique_elements_treatment)
        if(length(idx) > 0) {
          return(count_in_same_node_treatment_thisCol[idx])
        } else {
          return(1)
        }
      })
    })
    
    count_in_same_node_control <- sapply(1:n_trees, function(j){
      column_control <- nodeMatrix_control[,j]
      unique_elements_control <- unique(column_control)
      
      count_in_same_node_control_thisCol <- sapply(unique_elements_control, function(x){
        this_idx_control <- which(column_control==x)
        if(length(this_idx_control) > 0 && !is.null(control_sample)) {
          this_count_control <- sum(control_sample[this_idx_control,j], na.rm=TRUE)
        } else {
          this_count_control <- length(this_idx_control)
        }
        return(max(1, this_count_control))
      })
      
      sapply(column_control, function(x){
        if(is.na(x)) return(1)
        idx <- which(x == unique_elements_control)
        if(length(idx) > 0) {
          return(count_in_same_node_control_thisCol[idx])
        } else {
          return(1)
        }
      })
    })
    
    P_treatment <- treatment_sample / count_in_same_node_treatment
    P_control <- control_sample / count_in_same_node_control
    P_treatment[is.na(P_treatment)] <- 0
    P_control[is.na(P_control)] <- 0
    
    pred.hat.datla <- predict(cf, newdata=data.train, predict.all = TRUE)$individual
    delta.hat.mat <- pred.hat.datla
    
    effect_errors <- matrix(NA, nrow=nrow(pred.hat.datla), ncol=ncol(pred.hat.datla))
    for(i in 1:ncol(pred.hat.datla)) {
      effect_errors[,i] <- pair.delta - pred.hat.datla[,i]
    }
    
    ydata_treatment_samples <- ydata[treatment_idx]
    ydata_control_samples <- ydata[control_idx]
    
    ydata_treatment_samples_mat <- matrix(rep(ydata_treatment_samples, n_trees), ncol = n_trees)
    ydata_control_samples_mat <- matrix(rep(ydata_control_samples, n_trees), ncol = n_trees)
    
    erro.hat.treatment <- ydata_treatment_samples_mat - 
      matrix(rep(rowMeans(P_treatment * ydata_treatment_samples), n_trees), ncol=n_trees)
    erro.hat.control <- ydata_control_samples_mat - P_control * ydata_control_samples
    
    a1 <- t(effect_errors) %*% effect_errors + diag(0.0001, n_trees)
    weighted_squared_treatment <- colSums(2*erro.hat.treatment^2 * P_treatment)
    weighted_squared_control <- colSums(2*erro.hat.control^2 * P_control)
    weighted_squared_error <- weighted_squared_treatment + weighted_squared_control 
    a2 <- matrix(-weighted_squared_error, n_trees, 1)
    a3 <- t(rbind(matrix(1,nrow=1,ncol=n_trees), diag(n_trees), -diag(n_trees)))
    a4 <- rbind(1, matrix(0,nrow=n_trees,ncol=1), matrix(-1,nrow=n_trees,ncol=1))
    
    QP <- solve.QP(a1, a2, a3, a4, 1)
    optimal_w <- QP$solution
    optimal_w <- as.matrix(optimal_w)
    optimal_w <- optimal_w*(optimal_w>0)
    optimal_w <- optimal_w/sum(optimal_w)
    
    equal.weight <- rep(1/n_trees, n_trees)
    
    tPE <- numeric(n_trees)
    weightwRF <- numeric(n_trees)
    
    for(index_s in 1:n_trees) {
      sample.num <- sample(length(train_idx), length(train_idx), replace=TRUE)
      tau.hat <- delta.hat.mat[, index_s]
      
      errorOOB <- 0
      OOB <- 0
      for(i in 1:length(train_idx)) {
        if(sum(sample.num == i) == 0) {
          errorOOB <- errorOOB + abs(pair.delta[i] - tau.hat[i])
          OOB <- OOB + 1
        }
      }
      
      if(OOB > 0 && errorOOB > 0) {
        tPE[index_s] <- (errorOOB/OOB)
        weightwRF[index_s] <- (OOB/errorOOB)^2
      } else {
        tPE[index_s] <- Inf
        weightwRF[index_s] <- 0
      }
    }
    
    if(sum(weightwRF) > 0) {
      weightwRF <- weightwRF / sum(weightwRF)
    } else {
      weightwRF <- equal.weight
    }
    
    weightCRF <- numeric(n_trees)
    order_tPE <- order(tPE)
    for(index_s in 1:n_trees) {
      weightCRF[index_s] <- sun.index(which(order_tPE == index_s), n_trees)
    }
    weightCRF <- weightCRF/sum(weightCRF)
    data.test <- data.frame(Y = ydata_test, Tr = Tr_test, dataset_ihdp[test_idx, ])
    
    pred.test.all <- predict(cf, newdata = data.test, predict.all = TRUE)$individual
    
    e_test <- predict(ps_model,newdata = data.frame(Xdata_test),type = "response")
    
    DRLearner.pred <- predict(rf_DR, newdata = Xdata_test)
    
    RLearner.pred <- predict(tau_model, newdata = Xdata_test)
    
    BART.pred <- predict(bart_fit, newdata = Xdata_test, type = "icate")
    BART.pred <- as.numeric(BART.pred)
    WCRF.pred <- pred.test.all %*% optimal_w
    CRF.pred <- pred.test.all %*% equal.weight
    WRF.pred <- pred.test.all %*% weightwRF
    QRF.pred <- pred.test.all %*% weightCRF
    
    M_n <- ncol(pred.test.all)
    n_test_samples <- length(ture.effect_test)
    
    tree_residuals <- matrix(NA, nrow = n_test_samples, ncol = M_n)
    for(m in 1:M_n) {
      tree_residuals[, m] <- ture.effect_test - pred.test.all[, m]
    }
    
    sd_vector <- apply(tree_residuals, 2, sd)
    mean_sd <- mean(sd_vector)
    cor_matrix <- cor(tree_residuals)
    
    numerator <- 0
    for(m in 1:(M_n-1)) {
      for(m_prime in (m+1):M_n) {
        rho <- cor_matrix[m, m_prime]
        numerator <- numerator + rho * sd_vector[m] * sd_vector[m_prime]
      }
    }
    numerator <- (2 / (M_n * (M_n - 1))) * numerator
    denominator <- mean_sd^2
    rho_bar <- numerator / denominator
    
    mse_result <- c(
      WCRF = mean((ture.effect_test - WCRF.pred)^2),
      CRF = mean((ture.effect_test - CRF.pred)^2),
      WRF = mean((ture.effect_test - WRF.pred)^2),
      QRF = mean((ture.effect_test - QRF.pred)^2),
      
      RLearner = mean((ture.effect_test - RLearner.pred)^2),
      
      DRLearner = mean((ture.effect_test - DRLearner.pred)^2),
      
      BART = mean((ture.effect_test - BART.pred)^2)
    )
    
    mae_result <- c(
      WCRF = mean(abs(ture.effect_test - WCRF.pred)),
      CRF = mean(abs(ture.effect_test - CRF.pred)),
      WRF = mean(abs(ture.effect_test - WRF.pred)),
      QRF = mean(abs(ture.effect_test - QRF.pred)),
      
      RLearner = mean(abs(ture.effect_test - RLearner.pred)),
      
      DRLearner = mean(abs(ture.effect_test - DRLearner.pred)),
      
      BART = mean(abs(ture.effect_test - BART.pred))
    )
   
    
    squared_errors_result <- data.frame(
      
      WCRF = (ture.effect_test - WCRF.pred)^2,
      
      CRF = (ture.effect_test - CRF.pred)^2,
      
      WRF = (ture.effect_test - WRF.pred)^2,
      
      QRF = (ture.effect_test - QRF.pred)^2,
      
      RLearner =
        (ture.effect_test - RLearner.pred)^2,
      
      DRLearner =
        (ture.effect_test - DRLearner.pred)^2,
      
      BART =
        (ture.effect_test - BART.pred)^2,
      
      Iteration = success_count + 1
    )
    
    absolute_errors_result <- data.frame(
      
      WCRF = abs(ture.effect_test - WCRF.pred),
      
      CRF = abs(ture.effect_test - CRF.pred),
      
      WRF = abs(ture.effect_test - WRF.pred),
      
      QRF = abs(ture.effect_test - QRF.pred),
      
      RLearner =
        abs(ture.effect_test - RLearner.pred),
      
      DRLearner =
        abs(ture.effect_test - DRLearner.pred),
      
      BART =
        abs(ture.effect_test - BART.pred),
      
      Iteration = success_count + 1
    )
    
    
   
    
    list(
     
      mse = mse_result,
      
      mae = mae_result,
      
      squared_errors = squared_errors_result,
      
      absolute_errors = absolute_errors_result,
      
      rho_bar = rho_bar,
      
      success = TRUE
    )
    
  }, error = function(e) {
    
    
    list(
      success = FALSE,
      error_message = e$message
    )
  })
  
  if(result$success) {
    
    success_count <- success_count + 1

    all_mse[success_count, ] <- result$mse

    all_mae[success_count, ] <- result$mae

    all_squared_errors[[success_count]] <- result$squared_errors

    all_absolute_errors[[success_count]] <- result$absolute_errors

    all_rho_bar[success_count] <- result$rho_bar
  }
}

mean_mse <- colMeans(
  all_mse,
  na.rm = TRUE
)

sd_mse <- apply(
  all_mse,
  2,
  sd,
  na.rm = TRUE
)

mean_mae <- colMeans(
  all_mae,
  na.rm = TRUE
)

sd_mae <- apply(
  all_mae,
  2,
  sd,
  na.rm = TRUE
)

results <- data.frame(
  Method = method_names,
  Mean_MSE = as.numeric(mean_mse),
  SD_MSE = as.numeric(sd_mse),
  Mean_MAE = as.numeric(mean_mae),
  SD_MAE = as.numeric(sd_mae)
)

results <- results[
  order(results$Mean_MSE),
]

rownames(results) <- NULL


print(results)

baseline_method <- "CRF" 

if (!baseline_method %in% results$Method) {
  baseline_method <- results$Method[1]
}

baseline_mae <- results$Mean_MAE[results$Method == baseline_method]


plot_data <- results %>%
  mutate(
    Relative_MASE = Mean_MAE / baseline_mae
  )

plot_data$Method <- as.character(plot_data$Method)
plot_data$Method[plot_data$Method == "QRF"] <- "Cesàro RF"
plot_data$Method[plot_data$Method == "RLearner"] <- "R"
plot_data$Method[plot_data$Method == "DRLearner"] <- "DR"

plot_data$Method <- factor(
  plot_data$Method, 
  levels = c("WCRF", "CRF", "WRF", "Cesàro RF", "R", "DR", "BART")
)

print(plot_data)


map_to_plot <- function(y) {
  ifelse(y <= 1.05,
         0.8 + (y - 0.8) * 10,       
         ifelse(y <= 1.50,
                3.3 + (y - 1.05) * 3,   
                ifelse(y <= 2.10,
                       4.65 + (y - 1.50) * 1.5, 
                       5.8))                
  )
}

plot_data_mapped <- plot_data %>%
  mutate(
    y_plot = map_to_plot(Relative_MASE)
  )

break_positions <- map_to_plot(c(0.80, 0.85, 0.90, 0.95, 1.00, 1.05, 1.50, 2.10, 8.00))
break_labels <- c("0.80", "0.85", "0.90", "0.95", "1.00", "1.05", "1.50", "2.10", "8")

p_relative_MASE <- ggplot(plot_data_mapped, aes(x = Method, y = y_plot, fill = Method)) +
  geom_bar(stat = "identity", width = 0.7) +
  
  geom_hline(yintercept = map_to_plot(1), linetype = "dashed", color = "black", linewidth = 0.8) +
  
  annotate("rect", xmin = -Inf, xmax = Inf, 
           ymin = map_to_plot(1.05) + 0.1, ymax = map_to_plot(1.05) + 0.2, 
           fill = "white", color = "black") +
  
  annotate("rect", xmin = -Inf, xmax = Inf, 
           ymin = map_to_plot(2.10) + 0.1, ymax = map_to_plot(2.10) + 0.2, 
           fill = "white", color = "black") +
  
  labs(x = NULL, y = "Relative MASE", title = " ") +
  theme_classic() +
  theme(
    legend.position = "none",
    panel.border = element_rect(color = "black", fill = NA, linewidth = 1),
    axis.title.y = element_text(size = 18, margin = margin(r = 15)),
    axis.text.x = element_text(angle = 45, hjust = 1, size = 12),
    axis.text.y = element_text(size = 12)
  ) +
  scale_y_continuous(
    breaks = break_positions,
    labels = break_labels,
    limits = c(0, 6.5), 
    expand = c(0, 0)
  )

print(p_relative_MASE)